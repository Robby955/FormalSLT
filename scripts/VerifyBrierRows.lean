/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.VerifiedBrierChecker
import FormalSLT.Applications.VerifiedBrierFixed
import FormalSLT.Applications.ProductBrier

/-! Read one normalized request from stdin. No proof or code is loaded from the issuer. -/

open FormalSLT.Applications VerifiedBrierRows VerifiedBrierRisk VerifiedBrierChecker

private structure Request where
  headers : List String
  scale : Nat
  delta : String
  rows : Nat
  text : String
  observed : String
  upper : String
  fixed : Option String
  selected : Option Nat
  variance : Option String
  weights : List String
  optimized : Bool
  quarter : Bool
  product : Option Bool
  scores : List String
  caps : List String
  deriving Lean.FromJson

private def readRat (s : String) : Except String ℚ := do
  let invalid := "Expected a reduced nonnegative rational"
  let (num, den) ← match s.splitOn "/" with
    | [a] => pure (a, "1")
    | [a, b] => pure (a, b)
    | _ => throw invalid
  let some a := num.toNat? | throw invalid
  let some b := den.toNat? | throw invalid
  if b == 0 then throw invalid
  let q := (a : ℚ) / b
  if toString q != s then throw invalid
  return q

private def checkMinimum {K scale : Nat} (rs : List (Row K scale)) (δ : ℚ) (c : Blend K) (bound : Endpoint) :
    Bool := by
  by_cases h : K = 2
  · subst K
    exact checkOptimal rs δ c bound
  · exact false

private def checkReport (req : Request) : Except String Unit := do
  let k := req.headers.length - 1
  if req.product.getD false && (req.quarter || req.selected.isSome) then
    throw "The product method requires a blend and a single bound method"
  let bound : Endpoint :=
    if req.product.getD false then ProductBrier.endpoint k
    else if req.quarter then QuarterBrier.endpoint
    else VerifiedBrierEndpoint.cap
  let δ ← readRat req.delta
  let m ← readRat req.observed
  let u ← readRat req.upper
  let card ← match req.selected with
  | some i => do
    if hi : i < k then
      let c : Selection k := ⟨⟨i, hi⟩, m, u⟩
      let rs ← verify (scale := req.scale) req.headers req.text (fun rows ↦ checkSelected rows δ c bound)
      if rs.length != req.rows then throw "Incorrect row count"
      let some v := req.variance | throw "Missing Bessel variance"
      if (← readRat v) != bessel rs c.index then throw "Incorrect Bessel variance"
      pure k
    else throw "Selected column out of range"
  | none => do
    let qs := (← req.weights.mapM readRat).toArray
    if h : qs.size = k then
      let c : Blend k := ⟨fun i ↦ qs[i.val]'(h.symm ▸ i.isLt), m, u⟩
      let rs ← verify (scale := req.scale) req.headers req.text (fun rows ↦ checkBlend rows δ c bound)
      if rs.length != req.rows then throw "Incorrect row count"
      if req.optimized && !checkMinimum rs δ c bound then throw "Weights do not minimize the objective"
      if (← req.scores.mapM readRat) != List.ofFn (score rs) then throw "Incorrect model means"
      if (← req.caps.mapM readRat) != List.ofFn (fun i ↦ pairUpper rs δ i i bound) then
        throw "Incorrect model bounds"
      pure (k * k)
    else throw "Incorrect weight count"
  if let some f := req.fixed then
    if (← readRat f) != VerifiedBrierFixed.upper card req.rows δ m then
      throw "Incorrect fixed-horizon bound"

private def runRequest (s : String) : Except String String := do
  let req : Request ← Lean.fromJson? (← Lean.Json.parse s)
  checkReport req
  -- Older checkers ignore unknown fields. Confirm this dispatch explicitly.
  return if req.product.getD false then "VERIFIED product" else "VERIFIED"

def main : IO UInt32 := do
  match runRequest (← (← IO.getStdin).readToEnd) with
  | .error e =>
    IO.eprintln s!"REJECTED {e}"
    return 1
  | .ok message =>
    IO.println message
    return 0
