/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.EnsembleBrierRisk

/-! # From bounded integer rows to Brier losses

Each row contributes once to each column and pair. Computing the paired errors before
summing preserves the joint observation, even when two columns have the same marginal
histogram. Neither a histogram nor a permutation proof is supplied by the issuer.
-/

namespace FormalSLT.Applications.VerifiedBrierRows

open IidBrierRiskCertificate EnsembleBrierRisk

/-- A binary label and a fixed-width vector of numerators on the declared scale. -/
abbrev Row (K scale : ℕ) := Bool × (Fin K → Fin (scale + 1))

variable {K scale : ℕ}

/-- Interpret each integer forecast as its exact probability. -/
noncomputable def observe (hs : 0 < scale) (r : Row K scale) : Observation K :=
  (r.1, fun i ↦ ⟨((r.2 i).val : ℝ) / scale, by
    have h : (0 : ℝ) < scale := by exact_mod_cast hs
    refine ⟨by positivity, (div_le_one h).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ (r.2 i).isLt⟩)

private def entry (r : Row K scale) (i : Fin K) : Bin := ⟨r.1, (r.2 i).val, 1⟩

def bins (rs : List (Row K scale)) (i : Fin K) : List Bin :=
  rs.map fun r ↦ entry r i

def pairs (rs : List (Row K scale)) (i j : Fin K) : PairBins :=
  rs.map fun r ↦ ((entry r i).errorUnits scale * (entry r j).errorUnits scale, 1)

private theorem pair_eq (hs : 0 < scale) (r : Row K scale) (i j : Fin K) :
    pairLoss (i, j) (observe hs r) =
      (((entry r i).errorUnits scale * (entry r j).errorUnits scale : ℕ) : ℝ) / scale ^ 2 := by
  obtain ⟨y, q⟩ := r
  have hq (a : Fin K) := Nat.le_of_lt_succ (q a).isLt
  have h : (0 : ℝ) < scale := by exact_mod_cast hs
  cases y <;> simp [pairLoss, observe, entry, Bin.errorUnits, Nat.cast_sub (hq _)]
    <;> field_simp
  ring

theorem pairs_match (rs : List (Row K scale)) (hs : 0 < scale) :
    Matches (fun a : Fin rs.length ↦ observe hs (rs.get a)) scale (pairs rs) := by
  intro i j
  apply List.Perm.of_eq
  rw [List.ofFn_comp' rs.get (fun r ↦ pairLoss (i, j) (observe hs r)), List.ofFn_get]
  simp only [pair_eq, values, pairs, List.flatMap_map]
  exact List.map_eq_flatMap

theorem bins_match (rs : List (Row K scale)) (hs : 0 < scale) (i : Fin K) :
    (List.ofFn (fun j : Fin rs.length ↦ brier i (observe hs (rs.get j)))).Perm
      (losses scale (bins rs i)) := by
  have diag (r : Row K scale) : brier i (observe hs r) =
      (((entry r i).errorUnits scale : ℝ) / scale) ^ 2 := by
    simpa only [brier, pairLoss, pow_two, Nat.cast_mul, div_mul_div_comm] using
      pair_eq hs r i i
  apply List.Perm.of_eq
  rw [List.ofFn_comp' rs.get (fun r ↦ brier i (observe hs r)), List.ofFn_get]
  simp only [diag, losses, bins, List.flatMap_map]
  exact List.map_eq_flatMap

theorem first_diagonal (rs : List (Row K scale)) (i : Fin K) :
    EnsembleBrierRisk.moment 1 (pairs rs i i) =
      IidBrierRiskCertificate.moment scale 1 (bins rs i) := by
  simp [EnsembleBrierRisk.moment, IidBrierRiskCertificate.moment, pairs, bins,
    Function.comp_def, pow_two, entry]

end FormalSLT.Applications.VerifiedBrierRows
