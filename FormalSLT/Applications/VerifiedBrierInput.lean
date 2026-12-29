/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.VerifiedBrierRows

/-! # Canonical input for the independent Brier verifier

The caller supplies the ordered schema and denominator. No column is dropped or inferred.
A final round trip binds successful decoding to the exact submitted text.
-/

namespace FormalSLT.Applications.VerifiedBrierInput

open VerifiedBrierRows

private def validName (s : String) : Bool :=
  !s.isEmpty && s.all (fun c : Char ↦ c.isAlphanum || c == '_' || c == '-')

private def parseNumerator (scale line : ℕ) (s : String) : Except String (Fin (scale + 1)) := do
  if s.length > 1024 then
    throw s!"Line {line} has a numerator longer than 1024 digits"
  let some q := s.toNat? | throw s!"Line {line} needs an unsigned integer forecast"
  if h : q ≤ scale then
    return ⟨q, Nat.lt_succ_of_le h⟩
  else
    throw s!"Line {line} has a forecast above the declared scale"

private def parseRow (K scale line : ℕ) (s : String) : Except String (Row K scale) := do
  let y :: fields := s.splitOn "," | throw s!"Line {line} is empty"
  if y != "0" && y != "1" then
    throw s!"Line {line} needs a binary outcome"
  let qs := (← fields.mapM (parseNumerator scale line)).toArray
  if h : qs.size = K then
    return (y == "1", fun i ↦ qs[i.val]'(h.symm ▸ i.isLt))
  else
    throw s!"Line {line} must contain exactly {K} forecasts"

private def parseRows (K scale : ℕ) (headers : List String) (text : String) :
    Except String (List (Row K scale)) := do
  if K == 0 || headers.length != K + 1 then
    throw "Supply the outcome column followed by at least one forecast column"
  if !headers.all validName || !decide headers.Nodup then
    throw "Column names must be distinct nonempty ASCII letters, digits, underscores or hyphens"
  if !text.endsWith "\n" then
    throw "The CSV must end with LF"
  let header :: lines := text.splitOn "\n" | throw "Missing header"
  if header != String.intercalate "," headers then
    throw "The CSV header differs from the declared column order"
  lines.dropLast.mapIdxM fun i s ↦ parseRow K scale (i + 2) s

private def fieldsOf {K scale : ℕ} (r : Row K scale) : List String :=
  (if r.1 then "1" else "0") :: List.ofFn fun i ↦ toString (r.2 i).val

private def encodeRow {K scale : ℕ} (r : Row K scale) : String :=
  String.intercalate "," (fieldsOf r)

/-- Canonical decimal integers, no quoting or padding, LF after every line including the last. -/
def encode {K scale : ℕ} (headers : List String) (rs : List (Row K scale)) : String :=
  String.intercalate "\n" (String.intercalate "," headers :: rs.map encodeRow) ++ "\n"

/-- Parse an outcome and exactly K forecast numerators per row under an external protocol. -/
def decode (K scale : ℕ) (headers : List String) (text : String) :
    Except String (List (Row K scale)) :=
  if 0 < scale then
    match parseRows K scale headers text with
    | .error msg => .error msg
    | .ok rs =>
      if 2 ≤ rs.length then
        if encode headers rs = text then .ok rs
        else .error "Use canonical unsigned decimal integers without leading zeros"
      else .error "At least two data rows are required"
  else .error "The forecast scale must be positive"

theorem decode_sound {K scale : ℕ} {headers : List String} {text : String}
    {rs : List (Row K scale)} (h : decode K scale headers text = .ok rs) :
    encode headers rs = text ∧ 2 ≤ rs.length ∧ 0 < scale := by
  unfold decode at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨by assumption, by assumption, by assumption⟩

private theorem fields_digits {K scale : ℕ} (r : Row K scale) {c : Char}
    (hc : c.isDigit = false) : ∀ s ∈ fieldsOf r, c ∉ s.toList := by
  intro s h hmem
  have hd : c.isDigit = true := by
    rcases List.mem_cons.mp h with h | h
    · subst s
      split at hmem <;> simp at hmem <;> subst c <;> decide
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      rw [Nat.toString_eq_repr, Nat.toList_repr] at hmem
      exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hmem
  simp [hc] at hd

private theorem row_no_lf {K scale : ℕ} (r : Row K scale) :
    '\n' ∉ (encodeRow r).toList := by
  have h := fields_digits r (c := '\n') (by decide)
  unfold encodeRow
  generalize fieldsOf r = l at *
  induction l with
  | nil => simp
  | cons a tail ih =>
    have ha := h a (by simp)
    specialize ih (fun s hs ↦ h s (List.mem_cons_of_mem a hs))
    cases tail with
    | nil => simpa using ha
    | cons b rest =>
      rw [String.intercalate_cons_cons, String.toList_append, String.toList_append]
      simp only [List.mem_append, not_or]
      exact ⟨⟨ha, by decide⟩, ih⟩

private theorem separate {c : Char} {xs ys : List String} (hx : xs ≠ []) (hy : ys ≠ [])
    (hxs : ∀ s ∈ xs, c ∉ s.toList) (hys : ∀ s ∈ ys, c ∉ s.toList)
    (he : (String.singleton c).intercalate xs = (String.singleton c).intercalate ys) :
    xs = ys := by
  have h := String.toList_split_intercalate hxs
  rw [he, String.toList_split_intercalate hys, if_neg hy, if_neg hx] at h
  exact h.symm

private theorem row_injective {K scale : ℕ} :
    Function.Injective (encodeRow (K := K) (scale := scale)) := by
  intro a b h
  have he := separate (c := ',') (xs := fieldsOf a) (ys := fieldsOf b)
    (by simp [fieldsOf]) (by simp [fieldsOf]) (fields_digits a (by decide))
    (fields_digits b (by decide)) h
  obtain ⟨hy, hv⟩ := List.cons.inj he
  apply Prod.ext
  · cases ha : a.1 <;> cases hb : b.1 <;> simp [ha, hb] at hy ⊢
  · funext i
    apply Fin.ext
    have hi := congrFun (List.ofFn_injective hv) i
    have e := congrArg (fun s : String ↦ Nat.ofDigitChars 10 s.toList 0) hi
    simpa only [Nat.toString_eq_repr, Nat.toList_repr, Nat.ofDigitChars_ten_toDigits] using e

private theorem header_prefix (header : String) (body : List String) :
    String.intercalate "\n" (header :: body) =
      header ++ String.intercalate "\n" ("" :: body) := by
  simpa only [String.append_empty] using
    (String.intercalate_cons_append (s := "\n") (t := header) (u := "") (l := body))

/-- Even an arbitrary fixed header cannot hide a difference in the data rows. -/
theorem encode_injective {K scale : ℕ} (headers : List String) :
    Function.Injective (encode (K := K) (scale := scale) headers) := by
  intro rs rs' he
  unfold encode at he
  rw [header_prefix, header_prefix (body := rs'.map encodeRow)] at he
  have hc := congrArg String.toList he
  simp only [String.toList_append, List.append_cancel_right_eq, List.append_cancel_left_eq] at hc
  have hrows (xs : List (Row K scale)) : ∀ s ∈ "" :: xs.map encodeRow, '\n' ∉ s.toList := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · simp
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
      exact row_no_lf r
  have h := separate (by simp) (by simp) (hrows rs) (hrows rs') (String.toList_inj.mp hc)
  exact (List.map_injective_iff.mpr row_injective) (List.cons.inj h).2

/-- A successful check on an encoded prefix recovers that exact ordered prefix. -/
theorem decode_encode_eq {K scale : ℕ} {headers : List String} {rs rs' : List (Row K scale)}
    (h : decode K scale headers (encode headers rs) = .ok rs') : rs' = rs :=
  encode_injective headers (decode_sound h).1

end FormalSLT.Applications.VerifiedBrierInput
