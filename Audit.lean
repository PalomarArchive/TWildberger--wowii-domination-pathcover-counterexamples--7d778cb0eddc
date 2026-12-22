/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Skeleton Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All three public theorems in `Solution.lean`
   (`WrittenOnTheWallII.GraphConjecture234.conjecture234`,
   `WrittenOnTheWallII.GraphConjecture248.conjecture248`, and
   `WrittenOnTheWallII.GraphConjecture264.conjecture264`) depend strictly on standard Lean axioms
   inside `{propext, Classical.choice, Quot.sound}` (`0` custom or unpermitted axioms).
2. Every declaration segment in `Challenge.lean` from `@[expose] public section` through the end of
   the file appears byte-for-byte verbatim and in exact order inside `Solution.lean`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``WrittenOnTheWallII.GraphConjecture234.conjecture234,
    ``WrittenOnTheWallII.GraphConjecture248.conjecture248,
    ``WrittenOnTheWallII.GraphConjecture264.conjecture264
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startTag := "@[expose] public section"
  let stubSep := ":" ++ "= by\n  " ++ "sor" ++ "ry"
  match (chalSrc.splitOn startTag).drop 1, (solSrc.splitOn startTag).drop 1 with
  | [cBody], [sBody] =>
    let stubs := cBody.splitOn stubSep
    if stubs.length != 4 then
      throwError m!"Expected 3 challenge theorems (4 segments), found {stubs.length} segments"
    let mut cursor := sBody
    for idx in [:stubs.length] do
      let seg := stubs[idx]!
      if idx == 0 then
        if !(cursor.startsWith (seg ++ ":= by\n")) then
          throwError "Initial declaration prefix in Solution.lean diverges from Challenge.lean!"
        cursor := (cursor.drop (seg.length + ":= by\n".length)).toString
      else if idx + 1 < stubs.length then
        let needle := seg ++ ":= by\n"
        match cursor.splitOn needle with
        | _proofLine :: rest =>
          if rest.isEmpty then
            throwError m!"Missing declaration segment {idx} in Solution.lean!"
          cursor := String.intercalate needle rest
        | [] => throwError m!"Declaration segment {idx} missing in Solution.lean!"
      else
        if !(cursor.endsWith seg) then
          throwError "Trailing end-of-namespace block in Solution.lean diverges from Challenge.lean!"
  | _, _ =>
    throwError "Expected single `@[expose] public section` block in Challenge.lean and Solution.lean"

#check WrittenOnTheWallII.GraphConjecture234.conjecture234
#check WrittenOnTheWallII.GraphConjecture248.conjecture248
#check WrittenOnTheWallII.GraphConjecture264.conjecture264
#print axioms WrittenOnTheWallII.GraphConjecture234.conjecture234
#print axioms WrittenOnTheWallII.GraphConjecture248.conjecture248
#print axioms WrittenOnTheWallII.GraphConjecture264.conjecture264
