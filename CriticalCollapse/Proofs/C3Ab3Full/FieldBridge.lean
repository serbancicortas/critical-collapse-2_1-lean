module

public import CriticalCollapse.Proofs.Loc4A.Average
public import CriticalCollapse.Proofs.ZClass.End
public import CriticalCollapse.Proofs.Inv.FieldClasses

@[expose] public section

namespace CriticalCollapse.C3Ab3Full

open Set Flat CriticalCollapse.Inv ZClass

/-- Coordinate word for a field partial, with the outer derivative last in the
flat toolkit's word convention. -/
def fieldWord {n : ℕ} (d : Fin n → Fin 2) : List Bool :=
  (List.ofFn (fun i => decide (d i = 0))).reverse

/-- Graph node C3-W1: the landed multilinear field partial and
the flat toolkit's ordered within-domain coordinate derivatives agree. -/
theorem fieldPartial_eq_word {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f S)
    (n : ℕ) (hn : n ≤ m) (d : Fin n → Fin 2) (p : ℝ × ℝ) (hp : p ∈ S) :
    fieldPartial n S f p d = flatWordDerivative S (fieldWord d) f p := by
  induction n generalizing p with
  | zero => simp [fieldPartial, fieldWord, flatWordDerivative]
  | succ n ih =>
    have hlt : (n : WithTop ℕ∞) < (m : WithTop ℕ∞) := by
      exact_mod_cast (Nat.lt_of_succ_le hn)
    have hd := hf.differentiableOn_iteratedFDerivWithin hlt hS p hp
    have he : EqOn (fun q => fieldPartial n S f q (Fin.tail d))
        (flatWordDerivative S (fieldWord (Fin.tail d)) f) S :=
      fun q hq => ih (by omega) (Fin.tail d) q hq
    have hc : coordDir (d 0) = if decide (d 0 = 0) then (1, 0) else (0, 1) := by
      simp [coordDir]
    have hv : fieldPartial (n + 1) S f p d =
        fderivWithin ℝ (fun q => fieldPartial n S f q (Fin.tail d)) S p
          (coordDir (d 0)) := by
      unfold fieldPartial
      rw [iteratedFDerivWithin_succ_apply_left,
        fderivWithin_continuousMultilinear_apply_const_apply (hS p hp) hd]
      rfl
    rw [hv, fderivWithin_congr' he hp, hc]
    simp only [fieldWord, List.ofFn_succ, List.reverse_cons, flACm3_word_append]
    by_cases hd0 : d 0 = 0 <;>
      simp [hd0, flatWordDerivative, flatDρ, flatDt, Fin.tail] <;> rfl

/-- Graph node C3-W1: a coordinate field partial of A[F] is
the landed arcsine average of the matching within-interval derivative. -/
theorem fieldPartial_flatA {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) (n : ℕ) (hn : n ≤ m)
    (d : Fin n → Fin 2) (p : ℝ × ℝ) (hp : p ∈ flatTriangle t₀ δ) :
    fieldPartial n (flatTriangle t₀ δ) (fun q => flatA F q.2 q.1) p d =
      arcsineAvg ((fieldWord d).count true)
        (iteratedDerivWithin n F (Icc t₀ (t₀ + δ))) p := by
  rw [fieldPartial_eq_word (flACm3_triangle_uniqueDiff hδ)
    (flACm3_contDiffOn hδ hF) n hn d p hp]
  have hlen : (fieldWord d).length = n := by simp [fieldWord]
  simpa only [arcsineAvg, hlen] using flACm3_word_formula hδ hF (fieldWord d)
    (by simpa only [hlen] using hn) p hp

/-- Graph node C3-W1: the combined seminorm depends only
on the values on its closed domain. -/
theorem zSemi_congr {α : ℝ} {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g D) : zSemi α D f = zSemi α D g := by
  have hH : ZClass.holderSemi (α - 1 / 2) D f =
      ZClass.holderSemi (α - 1 / 2) D g := by
    unfold ZClass.holderSemi
    exact iSup_congr fun p => iSup_congr fun hp => iSup_congr fun q =>
      iSup_congr fun hq => by rw [he hp, he hq]
  have hW : weightedSemi α D f = weightedSemi α D g := by
    unfold weightedSemi
    exact iSup_congr fun p => iSup_congr fun hp => iSup_congr fun q =>
      iSup_congr fun hq => by rw [he hp, he hq]
  exact congrArg₂ (· + ·) hH hW

/-- Graph node C3-W1: conversion of the finite
combined endpoint seminorm to the landed real-valued field seminorms. -/
theorem fieldSemis_bound {n : ℕ} {α C : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hZ : ∀ d : Fin n → Fin 2,
      zSemi α D (fun p => fieldPartial n D f p d) ≤ ENNReal.ofReal C) :
    BddAbove (fieldHolderSet n (α - 1 / 2) D f) ∧
    BddAbove (fieldWeightedSet n α D f) ∧
    fieldCombinedSemi n (α - 1 / 2) α D f ≤ C := by
  let H := fun d : Fin n → Fin 2 =>
    ZClass.holderSemi (α - 1 / 2) D (fun p => fieldPartial n D f p d)
  let W := fun d : Fin n → Fin 2 =>
    weightedSemi α D (fun p => fieldPartial n D f p d)
  have hfin (d : Fin n → Fin 2) : H d ≠ ⊤ ∧ W d ≠ ⊤ := by
    have hz : zSemi α D (fun p => fieldPartial n D f p d) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hZ d)
    exact ⟨ne_top_of_le_ne_top hz le_self_add, ne_top_of_le_ne_top hz le_add_self⟩
  have hsum (d : Fin n → Fin 2) : (H d).toReal + (W d).toReal ≤ C := by
    rw [← ENNReal.toReal_add (hfin d).1 (hfin d).2]
    exact ENNReal.toReal_le_of_le_ofReal hC (hZ d)
  have hquotH (d : Fin n → Fin 2) {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D)
      (hpq : p ≠ q) :
      |fieldPartial n D f p d - fieldPartial n D f q d| / euclDist p q ^ (α - 1 / 2) ≤
        (H d).toReal := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (euclDist_pos hpq) _)).2
    exact abs_sub_le_holderSemi (hfin d).1 hp hq
  have hquotW (d : Fin n → Fin 2) {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D)
      (hpq : 0 < euclDist p q) (hd : euclDist p q ≤ p.1 / 2) :
      p.1 ^ (1 / 2 : ℝ) * |fieldPartial n D f p d - fieldPartial n D f q d| /
        euclDist p q ^ α ≤ (W d).toReal := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hpq _)).2
    exact weighted_le_weightedSemi (hfin d).2 hp hq hpq hd
  refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩, ?_⟩
  · rintro r ⟨d, p, hp, q, hq, hpq, rfl⟩
    exact (hquotH d hp hq hpq).trans (by linarith [hsum d, ENNReal.toReal_nonneg (a := W d)])
  · rintro r ⟨d, p, hp, q, hq, -, hpq, hd, rfl⟩
    exact (hquotW d hp hq hpq hd).trans (by linarith [hsum d, ENNReal.toReal_nonneg (a := H d)])
  · apply Real.sSup_le _ hC
    rintro r ⟨d, rfl⟩
    have hH : fieldHolderSemiFor n (α - 1 / 2) D f d ≤ (H d).toReal := by
      apply Real.sSup_le _ ENNReal.toReal_nonneg
      rintro r ⟨p, hp, q, hq, hpq, rfl⟩
      exact hquotH d hp hq hpq
    have hW : fieldWeightedSemiFor n α D f d ≤ (W d).toReal := by
      apply Real.sSup_le _ ENNReal.toReal_nonneg
      rintro r ⟨p, hp, q, hq, -, hpq, hd, rfl⟩
      exact hquotW d hp hq hpq hd
    exact (add_le_add hH hW).trans (hsum d)

end CriticalCollapse.C3Ab3Full
