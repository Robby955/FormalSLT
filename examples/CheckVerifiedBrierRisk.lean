import FormalSLT.Applications.VerifiedBrierChecker
import FormalSLT.Applications.VerifiedBrierFixed

open FormalSLT.Applications.VerifiedBrierEndpoint
open FormalSLT.Applications.VerifiedBrierRows
open FormalSLT.Applications.VerifiedBrierInput
open FormalSLT.Applications.VerifiedBrierRisk
open FormalSLT.Applications.VerifiedBrierChecker
open FormalSLT.Applications.VerifiedBrierFixed

#check mean_eq
#check le_roundUp
#check sqrtUp_nonneg
#check sqrtUp_sq
#check logBound_sound
#check cap_sound
#check pairs_match
#check bins_match
#check first_diagonal
#check decode_sound
#check encode_injective
#check decode_encode_eq
#check selected_observed
#check blend_observed
#check optimal_sound
#check selected_sound
#check blend_sound
#check verify_ok
#check verify_prefix
#check bessel_eq
#check selected_text_sound
#check blend_text_sound
#check fixed_selected_sound
#check fixed_blend_sound

#print axioms mean_eq
#print axioms le_roundUp
#print axioms sqrtUp_nonneg
#print axioms sqrtUp_sq
#print axioms logBound_sound
#print axioms cap_sound
#print axioms pairs_match
#print axioms bins_match
#print axioms first_diagonal
#print axioms decode_sound
#print axioms encode_injective
#print axioms decode_encode_eq
#print axioms selected_observed
#print axioms blend_observed
#print axioms optimal_sound
#print axioms selected_sound
#print axioms blend_sound
#print axioms verify_ok
#print axioms verify_prefix
#print axioms bessel_eq
#print axioms selected_text_sound
#print axioms blend_text_sound
#print axioms fixed_selected_sound
#print axioms fixed_blend_sound

namespace FormalSLT.Examples.CheckVerifiedBrierRisk

-- With two rows and δ = 1/3 the dyadic ceiling on log(4 / δ) is 13/5.
-- A perfect column has zero variance and endpoint (5/2) * (13/5 + 7/10) = 33/4.
private def perfect : List (Row 2 1) := [(false, ![0, 0]), (true, ![1, 1])]

example : checkSelected perfect (1/3) ⟨0, 0, 33/4⟩ = true := by decide +kernel
example : checkSelected perfect (1/3) ⟨1, 0, 33/4⟩ = false := by decide +kernel
example : checkSelected perfect (1/3) ⟨0, 0, 0⟩ = false := by decide +kernel

-- Pair penalty 13/5 + 2 * 7/10 = 4. A constant zero product has cap 10.
-- Products [0,1] have mean 1/2 and Bessel variance 1/2, hence cap 13.
private def opposite : List (Row 2 1) := [(false, ![0, 1]), (false, ![1, 0])]
private def together : List (Row 2 1) := [(false, ![0, 0]), (false, ![1, 1])]
private def half : Blend 2 := ⟨![1/2, 1/2], 1/4, (10 + 13) / 2⟩

-- Identical column histograms, different within-row products.
example : checkBlend opposite (1/3) half = true := by decide +kernel
example : checkBlend together (1/3) half = false := by decide +kernel
example : checkBlend opposite (1/3) { half with upper := 0 } = false := by decide +kernel

-- A flat objective accepts any simplex weight but still excludes negative mass.
example : checkOptimal perfect (1/3) ⟨![1/2, 1/2], 0, 10⟩ = true := by decide +kernel
example : checkBlend perfect (1/3) ⟨![2, -1], 0, 10⟩ = false := by decide +kernel

-- A single model is admissible but loses to the interior minimum here.
example : checkOptimal opposite (1/3) half = true := by decide +kernel
example : checkBlend opposite (1/3) ⟨![1, 0], 1/2, 13⟩ = true := by decide +kernel
example : checkOptimal opposite (1/3) ⟨![1, 0], 1/2, 13⟩ = false := by decide +kernel

-- Constant zero and one losses force the optimum to the perfect model.
private def firstWins : List (Row 2 1) := [(false, ![0, 1]), (true, ![1, 0])]
private def lastWins : List (Row 2 1) := [(false, ![1, 0]), (true, ![0, 1])]

example : checkOptimal firstWins (1/3) ⟨![1, 0], 0, 10⟩ = true := by decide +kernel
example : checkOptimal lastWins (1/3) ⟨![0, 1], 0, 10⟩ = true := by decide +kernel

-- The same report checked against the raw CSV. Swapping just the last column
-- preserves its histogram but changes the squared error of the pooled forecast.
private def verifiedHalf (text : String) : Bool :=
  (verify (scale := 1) ["y", "a", "b"] text (fun rs ↦ checkBlend rs (1/3) half)).isOk

-- Exercise the string parser at runtime. The kernel checks below use the
-- canonical encoder and its injectivity, without reducing String.splitOn.
#guard verifiedHalf "y,a,b\n0,0,1\n0,1,0\n"
#guard !(verifiedHalf "y,a,b\n0,0,0\n0,1,1\n")

example (rs : List (Row 2 1)) (h : decode 2 1 ["y", "a", "b"] "y,a,b\n0,0,1\n0,1,0\n" = .ok rs) :
    verifiedHalf "y,a,b\n0,0,1\n0,1,0\n" = true := by
  have e : encode ["y", "a", "b"] opposite = "y,a,b\n0,0,1\n0,1,0\n" := by decide +kernel
  rw [← e] at h ⊢
  have eq := decode_encode_eq h
  subst rs
  unfold verifiedHalf verify
  rw [h]
  decide +kernel

example (rs : List (Row 2 1)) :
    verify ["y", "a", "b"] "y,a,b\n0,0,0\n0,1,1\n"
      (fun rows ↦ checkBlend rows (1/3) half) ≠ .ok rs := by
  intro h
  have e : encode ["y", "a", "b"] together = "y,a,b\n0,0,0\n0,1,1\n" := by decide +kernel
  rw [← e] at h
  have hbad : checkBlend together (1/3) half = false := by decide +kernel
  exact Bool.false_ne_true (hbad.symm.trans (verify_prefix h).2)

-- At δ = 1/12, log(2 * 2 / δ) has dyadic ceiling 4, giving radius 1 at n = 2.
example : upper 2 2 (1/12) (1/2) = 3/2 := by decide +kernel

end FormalSLT.Examples.CheckVerifiedBrierRisk
