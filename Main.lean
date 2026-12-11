import Lean.Data.Json
import RVerify.Check

/-! The executable `verifier`: what the Python wrapper talks to, as it talks to the decider. It
reads requests from its input, one to a line, and writes its answer to each on a line of its
output, both JSON, until its input ends.

A request is `{"ask": "verified", "sentence": ...}`, and the answer `{"ok": true}` if what the
tableau procedure decides of the sentence is proved, `{"ok": false}` if it is not, and
`{"error": ...}` with what is wrong with the sentence as written. Nothing is kept from one
request to the next, and nothing stops an answer that is long in coming, short of killing the
process. -/

open Lean (Json toJson)
open Tableau

def answer (request : Json) : Except String Json := do
  match ← request.getObjValAs? String "ask" with
  | "verified" => return toJson (verified (← request.getObjValAs? String "sentence" >>= Formula.parse))
  | ask => throw s!"{ask} is not something to ask"

partial def main : IO Unit := do
  let (stdin, stdout) := (← IO.getStdin, ← IO.getStdout)
  let rec serve : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return
    stdout.putStrLn <| Json.compress <| match Json.parse line >>= answer with
      | .ok value => Json.mkObj [("ok", value)]
      | .error e => Json.mkObj [("error", e)]
    stdout.flush
    serve
  serve
