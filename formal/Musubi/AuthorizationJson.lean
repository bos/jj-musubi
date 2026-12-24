import Lean.Data.Json
import Musubi.Authorization

namespace Musubi.Authorization.Json

open Lean (Json toJson)

private def request : String × Nat → Except String Request
  | ("sign", i) => .ok (.sign i)
  | ("abort", i) => .ok (.abort i)
  | ("commit", i) => .ok (.commit i)
  | ("withdraw", _) => .ok .withdraw
  | (k, _) => .error s!"unknown enrollment action {k}"

-- The session traces follow certificate 0 under a reusable invitation.
private def input : String → Except String Input
  | "sign" => .ok (.request (.sign 0))
  | "commit" => .ok (.request (.commit 0))
  | "withdraw" => .ok (.request .withdraw)
  | "remove" => .ok (.remove 0)
  | "removeOther" => .ok (.remove 1)
  | "publish" => .ok .publish
  | "notify" => .ok .notify
  | "admit" => .ok .admit
  | "service" => .ok .service
  | "close" => .ok .close
  | k => .error s!"unknown authorization event {k}"

private def install : String → Except String Install
  | "check" => .ok .check
  | "append" => .ok .append
  | "remove" => .ok .remove
  | "admit" => .ok .admit
  | "close" => .ok .close
  | k => .error s!"unknown ssh action {k}"

private def rows (initial : α) (advance : α → β → α) (view : α → Json)
    (actions : List β) : Json := Id.run do
  let mut state := initial
  let mut result := #[]
  for action in actions do
    state := advance state action
    result := result.push (view state)
  return toJson result

def reply (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "kind" with
  | "enroll" =>
    let actions ← (← j.getObjValAs? (List (String × Nat)) "requests").mapM request
    let single ← j.getObjValAs? Bool "single"
    let view (s : Ticket) := Json.mkObj [("valid", toJson s.valid),
      ("signed", toJson s.signed), ("issued", toJson s.issued)]
    return Json.mkObj [("ok", toJson true), ("rows", rows {} (enroll single) view actions)]
  | "tls" =>
    let view (s : Access) := Json.mkObj [("listed", toJson s.listed),
      ("cached", toJson s.cached), ("open", toJson (s.phase != .idle)),
      ("pending", toJson (s.phase == .pending))]
    let actions ← (← j.getObjValAs? (List String) "events").mapM input
    let observe xs := view ((events false 0 {} xs).foldl (step .tls) {})
    return Json.mkObj [("ok", toJson true),
      ("rows", rows [] (fun xs a => xs ++ [a]) observe actions)]
  | "ssh" =>
    let line := entry (← j.getObjValAs? String "key")
    let file ← j.getObjValAs? (List String) "file"
    let actions ← (← j.getObjValAs? (List String) "events").mapM install
    let start : Keys := { file, access := { listed := file.contains line } }
    let view (s : Keys) := Json.mkObj [("listed", toJson s.access.listed), ("file", toJson s.file)]
    return Json.mkObj [("ok", toJson true), ("command", toJson command),
      ("rows", rows start (edit line) view actions)]
  | k => throw s!"unknown authorization kind {k}"

end Musubi.Authorization.Json
