//! Cross-process publication exclusion and approval of one exact report token.
//!
//! Offered-history provenance lives in `offers`; approval only authorizes the content
//! represented by a report whose identity, basis, limits, operations, and bytes still match.

use std::fs;
use std::path::Path;

use serde::Deserialize;
use serde::Serialize;

use super::PublicationLimits;
use super::PublicationReport;

pub const APPROVAL_FILE: &str = "publication-approval";

/// The last report `musubi sync --outgoing` offered for approval, in brief, so that an
/// approval of its token that no longer matches can say what changed since.
pub const OFFERED_FILE: &str = "publication-offered.json";

/// A report as [`OFFERED_FILE`] keeps it.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct OfferedReport {
    pub token: String,
    pub pending: Vec<String>,
    pub basis: String,
    pub files: usize,
    pub bytes: u64,
    pub limits: PublicationLimits,
}

impl OfferedReport {
    pub fn of(report: &PublicationReport) -> Self {
        Self {
            token: report.token.clone(),
            pending: report.pending.clone(),
            basis: report.basis.clone(),
            files: report.files.len(),
            bytes: report.bytes,
            limits: report.limits,
        }
    }

    /// The report last offered for approval in `repo`, if any.
    pub fn load(repo: &Path) -> Option<Self> {
        serde_json::from_slice(&fs::read(repo.join("musubi").join(OFFERED_FILE)).ok()?).ok()
    }

    /// Records `report` as the one offered for approval, unless it is already.
    pub fn save(repo: &Path, report: &PublicationReport) -> std::io::Result<()> {
        let offered = Self::of(report);
        if Self::load(repo).as_ref() == Some(&offered) {
            return Ok(());
        }
        let json = serde_json::to_vec(&offered).map_err(std::io::Error::other)?;
        crate::files::replace(&repo.join("musubi").join(OFFERED_FILE), &json)
    }
}

/// Shared by CLI approval/cleanup and every sender, held before any attachment upload.
pub fn publication_lock(repo: &Path) -> std::io::Result<fs::File> {
    let path = repo.join("musubi/publication.lock");
    let file = fs::OpenOptions::new()
        .create(true)
        .read(true)
        .write(true)
        .truncate(false)
        .open(path)?;
    file.lock()?;
    Ok(file)
}

pub fn approve_publication(
    repo: &Path,
    report: &PublicationReport,
    token: &str,
) -> std::io::Result<bool> {
    if token != report.token {
        return Ok(false);
    }
    crate::files::replace(&repo.join("musubi").join(APPROVAL_FILE), token.as_bytes())?;
    Ok(true)
}

pub fn publication_approved(repo: &Path, report: &PublicationReport) -> bool {
    fs::read_to_string(repo.join("musubi").join(APPROVAL_FILE))
        .is_ok_and(|token| token == report.token)
}
