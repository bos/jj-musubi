/- Queries for the checks in docs/internals/conformance.md, "Moving op heads". -/
import Lean.Data.Json
import Musubi.OpHeadsMove

namespace Musubi.OpHeads.Json

open Lean (Json)

def getNats (j : Json) (k : String) : Except String (List Nat) := do
  return (← j.getObjValAs? (Array Nat) k).toList

private def event : Race.Event → Json
  | .lock => "lock"
  | .read hs => Json.mkObj [("read", Lean.toJson hs)]
  | .write (.add n) => Json.mkObj [("add", Lean.toJson n)]
  | .write (.del n) => Json.mkObj [("del", Lean.toJson n)]
  | .release => "release"

def reply (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "call" with
  | "same" =>
    return Json.mkObj [("ok", Json.bool true),
      ("same", Json.bool (same (← getNats j "a") (← getNats j "b")))]
  | "move" =>
    let p : Race.Plan := ⟨← getNats j "read", ← getNats j "new",
      ← j.getObjValAs? Bool "remove", 0⟩
    if p.new.isEmpty then throw "move requires a new head"
    let hs ← getNats j "heads"
    let moved := same hs p.read
    let final := if moved then p.todo.foldl Race.Act.apply hs else hs
    return Json.mkObj [("ok", Json.bool true), ("moved", Json.bool moved),
      ("events", Lean.toJson (p.events hs |>.map event)), ("heads", Lean.toJson final)]
  | c => throw s!"unknown call {c}"

end Musubi.OpHeads.Json
