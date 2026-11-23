//! What musubi prints, through jj's own formatting: labelled as jj labels what it prints,
//! and coloured as jj's `colors` config says, when `--color` or jj's `ui.color` says to.

use std::error::Error;
use std::fmt;
use std::io;
use std::io::Write;
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::time::Duration;
use std::time::Instant;

use jj_cli::cli_util::load_template_aliases;
use jj_cli::command_error::CommandError;
use jj_cli::command_error::ErrorHint;
use jj_cli::command_error::print_parse_diagnostics;
use jj_cli::formatter::Formatter;
use jj_cli::formatter::FormatterExt as _;
use jj_cli::formatter::HeadingLabeledWriter;
use jj_cli::formatter::PlainTextFormatter;
use jj_cli::template_builder;
use jj_cli::template_builder::TemplateLanguage;
use jj_cli::template_value::TemplateValue;
use jj_cli::templater::TemplateRenderer;
use jj_cli::ui::ColorChoice;
use jj_lib::config::ConfigLayer;
use jj_lib::config::ConfigSource;
use jj_lib::config::StackedConfig;
use jj_lib::settings::UserSettings;
use jj_lib::template_parser::TemplateDiagnostics;
use musubi_sync::progress::Activity;
use ratatui::crossterm::terminal::Clear;
use ratatui::crossterm::terminal::ClearType;

/// musubi's defaults in jj's config: its labels' colours, and its templates.
const DEFAULTS: &str = include_str!("defaults.toml");

/// The status musubi exits with when whoever reads its output stopped, as jj's does.
const UNREAD_STATUS: u8 = 3;

/// The status musubi exits with when interrupted, as a shell gives a command ^C ended.
const INTERRUPTED_STATUS: u8 = 130;

pub struct Ui {
    ui: jj_cli::ui::Ui,
    config: StackedConfig,
    /// Whether whoever reads what it prints has stopped, as `head` does in `musubi list |
    /// head`. The command carries on all the same, printing nothing more there.
    unread: AtomicBool,
    /// Whether the command was interrupted, and stopped what it could of what it was doing.
    interrupted: AtomicBool,
}

impl Ui {
    /// Prints as jj's config says, with colour as `color` says, if given, in place of
    /// `ui.color`.
    pub fn new(color: Option<ColorChoice>) -> anyhow::Result<Self> {
        let mut config = crate::settings::user_config()?;
        config.add_layer(ConfigLayer::parse(ConfigSource::Default, DEFAULTS)?);
        Self::with_config(config, color)
    }

    /// Prints without colour, reading none of jj's config, which may be what's wrong.
    pub fn plain() -> Self {
        let mut config = StackedConfig::with_defaults();
        config.extend_layers(jj_cli::config::default_config_layers());
        Self::with_config(config, Some(ColorChoice::Never)).expect("jj's defaults are valid")
    }

    fn with_config(mut config: StackedConfig, color: Option<ColorChoice>) -> anyhow::Result<Self> {
        if let Some(color) = color {
            let mut layer = ConfigLayer::empty(ConfigSource::CommandArg);
            layer.set_value("ui.color", color.to_string())?;
            config.add_layer(layer);
        }
        let ui = jj_cli::ui::Ui::with_config(&config).map_err(hinted)?;
        Ok(Self {
            ui,
            config,
            unread: AtomicBool::new(false),
            interrupted: AtomicBool::new(false),
        })
    }

    /// jj's config, as it prints by.
    pub fn config(&self) -> &StackedConfig {
        &self.config
    }

    /// Awaits `work`, showing on a terminal, once it has taken a moment, what `current`
    /// says it is doing, as jj shows a slow fetch; cleared once it's done.
    pub async fn while_waiting<T, F>(
        &self,
        work: impl Future<Output = T>,
        mut current: impl FnMut() -> F,
    ) -> T
    where
        F: Future<Output = Option<Activity>>,
    {
        let Some(mut output) = self.ui.progress_output() else {
            return work.await;
        };
        let mut work = std::pin::pin!(work);
        let mut tick = tokio::time::interval(Duration::from_secs(1) / 10);
        let shown_from = Instant::now() + Duration::from_millis(250);
        let mut frames = SPINNER.iter().cycle();
        // A question in flight, raced against the work, so that a slow answer never delays
        // noticing that the work is done.
        let mut asking = std::pin::pin!(None);
        // Clears the line once the work is done, however it ends.
        let mut guard = None;
        loop {
            tokio::select! {
                done = &mut work => return done,
                _ = tick.tick(), if asking.is_none() => asking.set(Some(current())),
                activity = async { asking.as_mut().as_pin_mut().expect("asking").await },
                    if asking.is_some() =>
                {
                    asking.set(None);
                    let Some(activity) = activity else { continue };
                    if Instant::now() < shown_from {
                        continue;
                    }
                    let frame = frames.next().copied().unwrap_or(' ');
                    let clear = format!("\r{}", Clear(ClearType::CurrentLine));
                    guard.get_or_insert_with(|| output.output_guard(clear.clone()));
                    // A terminal that doesn't say how wide it is may say 0.
                    let width = output.term_width().filter(|&w| w > 0).map_or(80, usize::from);
                    let line = progress_line(activity, frame, width);
                    write!(output, "{clear}{line}").ok();
                    output.flush().ok();
                }
            }
        }
    }

    /// Awaits `work`, showing `what` on a terminal meanwhile, cleared once it's done.
    pub async fn while_doing<T>(&self, what: &str, work: impl Future<Output = T>) -> T {
        let Some(mut output) = self.ui.progress_output() else {
            return work.await;
        };
        let _clear = output.output_guard(format!("\r{}", Clear(ClearType::CurrentLine)));
        write!(output, "\r{}{what}", Clear(ClearType::CurrentLine)).ok();
        output.flush().ok();
        work.await
    }

    /// Notes that the command was interrupted, so that it fails with the status that says so.
    pub fn interrupted(&self) {
        self.interrupted.store(true, Ordering::Relaxed);
    }

    /// Runs `wait`, which may block a while, showing `what` on a terminal meanwhile, cleared
    /// once it's done.
    pub fn while_blocked<T>(&self, what: &str, wait: impl FnOnce() -> T) -> T {
        let Some(mut output) = self.ui.progress_output() else {
            return wait();
        };
        let _clear = output.output_guard(format!("\r{}", Clear(ClearType::CurrentLine)));
        write!(output, "{what}").ok();
        output.flush().ok();
        wait()
    }

    /// jj's settings, for a template language.
    pub fn settings(&self) -> anyhow::Result<UserSettings> {
        Ok(UserSettings::from_config_and_home_dir(
            self.config.clone(),
            etcetera::home_dir().ok(),
        )?)
    }

    /// `text`, a template in jj's template language, for `language`, with the template
    /// aliases jj's config defines, as jj parses its own; warns of what jj would.
    pub fn parse_template<'a, C, L>(
        &self,
        language: &L,
        text: &str,
    ) -> anyhow::Result<TemplateRenderer<'a, C>>
    where
        C: Clone + TemplateValue + 'a,
        L: TemplateLanguage<'a> + ?Sized,
    {
        let aliases = load_template_aliases(&self.ui, &self.config).map_err(hinted)?;
        let mut diagnostics = TemplateDiagnostics::new();
        let template = template_builder::parse(language, &mut diagnostics, text, &aliases)
            .map_err(|err| hinted(err.into()))?;
        print_parse_diagnostics(&self.ui, "In template expression", &diagnostics)?;
        Ok(template)
    }

    /// Whether what it prints may be coloured.
    pub fn color(&self) -> bool {
        self.ui.color()
    }

    /// What the command prints for its own sake.
    pub fn stdout(&self) -> Box<dyn Formatter + '_> {
        self.ui.new_formatter(Watched {
            output: self.ui.stdout(),
            unread: &self.unread,
        })
    }

    /// What the command says beside it.
    pub fn stderr(&self) -> Box<dyn Formatter + '_> {
        self.ui.new_formatter(Watched {
            output: self.ui.stderr(),
            unread: &self.unread,
        })
    }

    /// A warning, after `Warning: `, on stderr.
    pub fn warning(&self) -> HeadingLabeledWriter<Box<dyn Formatter + '_>, &'static str> {
        self.stderr()
            .into_labeled("warning")
            .with_heading("Warning: ")
    }

    /// A hint, after `Hint: `, on stderr, unless jj's `ui.quiet` is set.
    pub fn hint(&self) -> HeadingLabeledWriter<Box<dyn Formatter + '_>, &'static str> {
        let quiet = self.ui.status_formatter().is_none();
        let formatter = if quiet {
            Box::new(PlainTextFormatter::new(io::sink()))
        } else {
            self.stderr()
        };
        formatter.into_labeled("hint").with_heading("Hint: ")
    }

    /// Prints clap's help, or its error, as jj does, returning the status to exit with.
    pub fn clap_error(&self, err: &clap::Error) -> ExitCode {
        let text = if self.color() {
            err.render().ansi().to_string()
        } else {
            err.render().to_string()
        };
        let mut output = if err.use_stderr() {
            self.stderr()
        } else {
            self.stdout()
        };
        // Raw, as clap styled it, which the formatter would show escaped.
        output.raw().and_then(|mut raw| write!(raw, "{text}")).ok();
        drop(output);
        self.status(ExitCode::from(err.exit_code().try_into().unwrap_or(2)))
    }

    /// Says how the command went, as jj does, returning the status to exit with.
    pub fn finish(&self, result: anyhow::Result<()>) -> ExitCode {
        let Err(err) = result else {
            return self.status(ExitCode::SUCCESS);
        };
        let hints = err
            .chain()
            .find_map(|cause| cause.downcast_ref::<Hinted>())
            .map_or(&[][..], |hinted| &hinted.hints);
        writeln!(self.ui.error_with_heading("Error: "), "{err}")
            .and_then(|()| jj_cli::command_error::print_error_sources(&self.ui, err.source()))
            .and_then(|()| self.print_hints(hints))
            .ok();
        if self.interrupted.load(Ordering::Relaxed) {
            return self.status(ExitCode::from(INTERRUPTED_STATUS));
        }
        ExitCode::FAILURE
    }

    /// Prints `hints` after an error, as jj does.
    fn print_hints(&self, hints: &[ErrorHint]) -> io::Result<()> {
        let mut formatter = self.stderr().into_labeled("hint");
        for hint in hints {
            write!(formatter.labeled("heading"), "Hint: ")?;
            match hint {
                ErrorHint::PlainText(text) => writeln!(formatter, "{text}")?,
                ErrorHint::Formatted(recorded) => {
                    recorded.replay(formatter.as_mut())?;
                    if !recorded.data().ends_with(b"\n") {
                        writeln!(formatter)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// `status`, unless whoever read the output stopped.
    fn status(&self, status: ExitCode) -> ExitCode {
        if self.unread.load(Ordering::Relaxed) {
            ExitCode::from(UNREAD_STATUS)
        } else {
            status
        }
    }
}

/// An error of jj's, with the hints jj prints after it.
#[derive(Debug)]
struct Hinted {
    error: Arc<dyn Error + Send + Sync>,
    hints: Vec<ErrorHint>,
}

impl fmt::Display for Hinted {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}

impl Error for Hinted {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        self.error.source()
    }
}

/// `err`, followed by `hint` on a line of its own when it ends the command, as jj prints its
/// hints, even under context added to it. A caller that puts `err` in a message of its own
/// leaves the hint out. Only `err`'s message survives, not its type, so give it a message
/// rather than an error that callers downcast.
pub fn with_hint(err: anyhow::Error, hint: impl Into<String>) -> anyhow::Error {
    anyhow::Error::new(Hinted {
        error: Arc::from(Box::<dyn Error + Send + Sync>::from(err)),
        hints: vec![ErrorHint::PlainText(hint.into())],
    })
}

/// Omit ready-to-run commands where shells could substitute another hub or hive.
/// zsh expands a leading `=`. Even inside double quotes, PowerShell and cmd expand
/// different characters, so stick to ordinary names and paths on Windows.
pub fn can_quote(text: &str) -> bool {
    !text.starts_with('=')
        && !text.chars().any(char::is_control)
        && (!cfg!(windows) || plain_windows_name(text))
}

fn plain_windows_name(text: &str) -> bool {
    !text.starts_with('@')
        // Backslashes before a closing double quote change how Windows reads the argument.
        && !text.ends_with('\\')
        && text
            .chars()
            .all(|c| c.is_alphanumeric() || r" \/._-+:,@".contains(c))
}

pub fn has_hint(err: &anyhow::Error) -> bool {
    err.chain().any(|cause| cause.is::<Hinted>())
}

/// Formats an error for a diagnostic retained after its structured hints would otherwise be
/// lost, as a reconnecting transport's last connection problem is.
pub fn message_with_hints(err: &anyhow::Error) -> String {
    let mut message = format!("{err:#}");
    if let Some(hinted) = err.chain().find_map(|cause| cause.downcast_ref::<Hinted>()) {
        for hint in &hinted.hints {
            message.push_str("\nHint: ");
            match hint {
                ErrorHint::PlainText(text) => message.push_str(text),
                ErrorHint::Formatted(recorded) => {
                    message.push_str(&String::from_utf8_lossy(recorded.data()));
                }
            }
        }
    }
    message
}

/// `text`, a path, say, quoted as a shell needs it to take it as one word, for a command a
/// hint names: unquoted if no shell would take any of its characters for anything else.
pub fn shell_word(text: &str) -> String {
    // Windows's shells take the `\` in a path as itself.
    let plain = |c: char| {
        c.is_ascii_alphanumeric() || "/._-+=:,@".contains(c) || (cfg!(windows) && c == '\\')
    };
    if !text.is_empty() && text.chars().all(plain) {
        text.to_owned()
    } else if cfg!(windows) {
        // A Windows path has no `"`.
        format!("\"{text}\"")
    } else {
        sh_word(text)
    }
}

/// Quotes `text` so that sh takes it as one word, such as a path with a space in it. Unlike
/// [`shell_word`], this always quotes for sh, even when musubi is built for Windows.
pub fn sh_word(text: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || "/._-+=:,@".contains(c);
    if !text.is_empty() && text.chars().all(plain) {
        text.to_owned()
    } else {
        format!("'{}'", text.replace('\'', r"'\''"))
    }
}

fn hinted(err: CommandError) -> anyhow::Error {
    anyhow::Error::new(Hinted {
        error: err.error,
        hints: err.hints,
    })
}

/// Writes to `output`; once whoever reads it has stopped, notes so, and writes nothing more
/// there, so that a command carries on, and does all it would.
struct Watched<'a, W> {
    output: W,
    unread: &'a AtomicBool,
}

impl<W: Write> Watched<'_, W> {
    fn unless_unread<T>(&self, result: io::Result<T>, otherwise: T) -> io::Result<T> {
        match result {
            Err(err) if err.kind() == io::ErrorKind::BrokenPipe => {
                self.unread.store(true, Ordering::Relaxed);
                Ok(otherwise)
            }
            result => result,
        }
    }
}

impl<W: Write> Write for Watched<'_, W> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        let written = self.output.write(buf);
        self.unless_unread(written, buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        let flushed = self.output.flush();
        self.unless_unread(flushed, ())
    }
}

/// What a spinner shows, a frame each tenth of a second.
const SPINNER: [char; 10] = ['⠋', '⠙', '⠹', '⠸', '⠼', '⠴', '⠦', '⠧', '⠇', '⠏'];

/// A line saying what a sync is doing, at most `width` columns, so that it never wraps: a
/// bar, as jj draws one, for a transfer, and otherwise a spinner.
fn progress_line(activity: Activity, frame: char, width: usize) -> String {
    let (what, done, total) = match activity {
        Activity::Asking => return clip(format!("Syncing with the hub {frame}"), width),
        Activity::Importing => return clip(format!("Importing commits {frame}"), width),
        Activity::Applying { done } => {
            return clip(format!("Applying operations: {done} {frame}"), width);
        }
        Activity::Sending { done, total } => ("Sending", done, total),
        Activity::Receiving { done, total } => ("Receiving", done, total),
    };
    #[expect(clippy::cast_precision_loss, reason = "a bar needs no more precision")]
    let fraction = if total == 0 {
        1.0
    } else {
        done as f64 / total as f64
    };
    let label = format!(
        "{what:<9} {:>3.0}% {} ",
        100.0 * fraction,
        bytes(done, total)
    );
    let bar = width.saturating_sub(label.chars().count() + 3);
    if bar == 0 {
        return clip(label, width);
    }
    format!("{label}[{}]", draw_bar(fraction, bar))
}

/// `line`, cut to leave the last of `width` columns free, where the cursor waits.
fn clip(line: String, width: usize) -> String {
    line.chars().take(width.saturating_sub(1)).collect()
}

/// `done` of `total` bytes, in the unit that suits `total`, as jj shows sizes.
pub(crate) fn bytes(done: u64, total: u64) -> String {
    let (unit, scale) = match total {
        ..0x10_0000 => ("KiB", 1u64 << 10),
        0x10_0000..0x4000_0000 => ("MiB", 1 << 20),
        _ => ("GiB", 1 << 30),
    };
    #[expect(clippy::cast_precision_loss, reason = "shown to a tenth")]
    let scaled = |bytes: u64| bytes as f64 / scale as f64;
    format!("{:.1}/{:.1} {unit}", scaled(done), scaled(total))
}

/// A bar `width` characters wide, `fraction` of it full, in eighths of a character.
fn draw_bar(fraction: f64, width: usize) -> String {
    const EIGHTHS: [char; 9] = [' ', '▏', '▎', '▍', '▌', '▋', '▊', '▉', '█'];
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        clippy::cast_precision_loss,
        reason = "clamped, and a bar is a few hundred characters at most"
    )]
    let ticks = (width as f64 * fraction.clamp(0.0, 1.0) * 8.0).round() as usize;
    let mut bar: String = std::iter::repeat_n('█', ticks / 8).collect();
    if bar.chars().count() < width {
        bar.push(EIGHTHS[ticks % 8]);
    }
    while bar.chars().count() < width {
        bar.push(' ');
    }
    bar
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands_must_keep_the_literal_destination() {
        assert!(can_quote(r"C:\team hubs\alpha"));
        assert!(!can_quote("alpha\nbeta"));
        assert!(!can_quote("=ls"));
        for word in [
            r"C:\hubs\$Team",
            r"C:\%TEAM%",
            "!TEAM!",
            "a`b",
            "a\"b",
            "a”b",
            "@target",
            r"é\\",
        ] {
            assert!(!plain_windows_name(word), "{word}");
            assert_eq!(can_quote(word), !cfg!(windows), "{word}");
        }
    }

    #[cfg(windows)]
    #[test]
    fn hints_quote_words_as_a_shell_needs() {
        assert_eq!(shell_word(r"C:\Users\me\app"), r"C:\Users\me\app");
        assert_eq!(
            shell_word(r"C:\Users\me\with space"),
            r#""C:\Users\me\with space""#
        );
    }

    /// A path in a hint, pasted into a shell, is the one word it was.
    #[cfg(unix)]
    #[test]
    fn hints_quote_words_as_a_shell_needs() {
        for (word, quoted) in [
            ("/home/me/src/app", "/home/me/src/app"),
            ("/home/me/with space", "'/home/me/with space'"),
            ("/home/me/it's", r"'/home/me/it'\''s'"),
            ("/home/me/$HOME*", "'/home/me/$HOME*'"),
            ("", "''"),
        ] {
            assert_eq!(shell_word(word), quoted);
            let echoed = std::process::Command::new("sh")
                .args(["-c", &format!("printf %s {quoted}")])
                .output()
                .unwrap();
            assert_eq!(String::from_utf8(echoed.stdout).unwrap(), word);
        }
    }

    /// What a user waiting on a sync sees at each step, on a terminal 60 columns wide.
    #[test]
    fn progress_lines() {
        let lines: Vec<String> = [
            Activity::Asking,
            Activity::Sending {
                done: 0,
                total: 3 << 20,
            },
            Activity::Receiving {
                done: 5 << 19,
                total: 40 << 20,
            },
            Activity::Receiving {
                done: 40 << 20,
                total: 40 << 20,
            },
            Activity::Importing,
            Activity::Applying { done: 12 },
            Activity::Sending {
                done: 300 << 10,
                total: 700 << 10,
            },
            Activity::Receiving {
                done: 3 << 30,
                total: 5 << 30,
            },
        ]
        .into_iter()
        .map(|activity| progress_line(activity, '⠹', 60))
        // Too narrow for a bar, or for the whole of a line.
        .chain([
            progress_line(Activity::Receiving { done: 1, total: 2 }, '⠹', 30),
            progress_line(Activity::Applying { done: 12 }, '⠹', 12),
        ])
        .collect();
        insta::assert_snapshot!(lines.join("\n"), @"
        Syncing with the hub ⠹
        Sending     0% 0.0/3.0 MiB [                              ]
        Receiving   6% 2.5/40.0 MiB [█▉                           ]
        Receiving 100% 40.0/40.0 MiB [████████████████████████████]
        Importing commits ⠹
        Applying operations: 12 ⠹
        Sending    43% 300.0/700.0 KiB [███████████▏              ]
        Receiving  60% 3.0/5.0 GiB [██████████████████            ]
        Receiving  50% 0.0/0.0 KiB 
        Applying op
        ");
    }
}
