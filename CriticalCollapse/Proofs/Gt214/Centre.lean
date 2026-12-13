module

public import CriticalCollapse.Proofs.GtCt14e.Main
public import CriticalCollapse.Proofs.C3xCont212.Smooth
public import CriticalCollapse.Proofs.C3xH2_198.Root

@[expose] public section
namespace CriticalCollapse.Gt214
open Set Abel Loc4 Loc4b GtCt14 ReadyD179 Flat CentreExt ZClass
open SmallSet2.Unique CriticalCollapse.Inv
open scoped ContDiff ENNReal

/-- Graph node GT-14p: the H2 radius has
a positive lower bound independent of the Hölder exponent. The base in
 is at least one, and its exponent is between -2 and -1. -/
theorem gt14p_uniformHolderRadius (Λ κ : ℝ) :
    0 < min 1 (min (delta14 (bigM2 Λ κ))
      (min (Real.sqrt (2 * bigM2 Λ κ))⁻¹
        ((2200 * smallL2 Λ κ ^ 4) ^ (-2 : ℝ)))) ∧
    ∀ α : ℝ, 1/2 < α → α < 1 →
      min 1 (min (delta14 (bigM2 Λ κ))
        (min (Real.sqrt (2 * bigM2 Λ κ))⁻¹
          ((2200 * smallL2 Λ κ ^ 4) ^ (-2 : ℝ)))) ≤ deltaH2 Λ α κ := by
  have hM : 4 ≤ bigM2 Λ κ := by
    dsimp [bigM2]; nlinarith [abs_nonneg Λ, sq_nonneg κ]
  have hM0 : 0 < bigM2 Λ κ := by linarith
  have hl : 1 ≤ smallL2 Λ κ := by
    dsimp [smallL2, bigL2]; nlinarith [sq_nonneg (bigM2 Λ κ)]
  have hb : 1 ≤ 2200 * smallL2 Λ κ ^ 4 := by
    have hs : 1 ≤ smallL2 Λ κ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (smallL2 Λ κ ^ 2 - 1)]
  refine ⟨?_, ?_⟩
  · exact lt_min (by norm_num) (lt_min
      (delta14_properties hM le_rfl).1
      (lt_min (inv_pos.mpr (Real.sqrt_pos.2 (by positivity)))
        (Real.rpow_pos_of_pos (by linarith) _)))
  · intro α hα hα1
    unfold deltaH2
    gcongr
    have hd : 0 < 1 - (α - 1/2) := by linarith
    have hi : 1 / (1 - (α - 1/2)) ≤ 2 := (div_le_iff₀ hd).2 (by linarith)
    linarith

/-- Graph node GT-14p (repaired by
, LOC4-SMOOTH):
one positive threshold, chosen before the interval, datum and Hölder
exponent and depending only on the C2 norm bound and |Λ|, gives the unique
classical centre solution, RC, both constraints, the X-alpha scalar
regularity for Hölder data, and smoothness for smooth data. -/
theorem gt14p (Λ : ℝ) (hΛ : Λ < 0) (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ δ₀ > 0, ∀ (t₀ δ : ℝ) (F : ℝ → ℝ),
      0 < δ → δ ≤ δ₀ → ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) →
      fC2Norm t₀ δ F ≤ κ →
      ∃ X : Triple, X ∈ classUJ Λ F t₀ δ ∧
        (∀ Y ∈ classUJ Λ F t₀ δ, EqOn Y.1 X.1 (deltaJ t₀ δ) ∧
          EqOn Y.2.1 X.2.1 (deltaJ t₀ δ) ∧ EqOn Y.2.2 X.2.2 (deltaJ t₀ δ)) ∧
        (∀ p ∈ centreTriangle t₀ (t₀+δ), p.1 < p.2 → 0 < toNullField X.1 p) ∧
        (∀ t ∈ Icc t₀ (t₀+δ), hawkingMass Λ (centreTriangle t₀ (t₀+δ))
          (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (t,t) = 0) ∧
        (∀ p ∈ centreTriangle t₀ (t₀+δ),
          GT03.constraintU (centreTriangle t₀ (t₀+δ))
            (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1)
            (toNullField X.2.2) p = 0 ∧
          GT03.constraintV (centreTriangle t₀ (t₀+δ))
            (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1)
            (toNullField X.2.2) p = 0) ∧
        (∀ α : ℝ, 1/2 < α → α < 1 →
          holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
            (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤ →
          ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ) ∧
          BddAbove (fieldCkSet 2 (deltaJ t₀ δ) X.2.2) ∧
          BddAbove (fieldHolderSet 2 (α-1/2) (deltaJ t₀ δ) X.2.2) ∧
          BddAbove (fieldWeightedSet 2 α (deltaJ t₀ δ) X.2.2)) ∧
        (ContDiffOn ℝ ∞ F (Icc t₀ (t₀+δ)) →
          ContDiffOn ℝ ∞ X.1 (deltaJ t₀ δ) ∧
          ContDiffOn ℝ ∞ X.2.1 (deltaJ t₀ δ) ∧
          ContDiffOn ℝ ∞ X.2.2 (deltaJ t₀ δ)) := by
  let M := bigM2 Λ κ
  let d := min 1 (min (delta14 M)
    (min (Real.sqrt (2*M))⁻¹ ((2200 * smallL2 Λ κ ^ 4) ^ (-2 : ℝ))))
  have hd := gt14p_uniformHolderRadius Λ κ
  have hM : 4 * (1 + |Λ|) ≤ M := by dsimp [M,bigM2]; nlinarith [sq_nonneg κ]
  obtain ⟨-, -, hmap⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  refine ⟨d, hd.1, ?_⟩
  intro t₀ δ F hδ hδd hF hFn
  have hδ14 : δ ≤ delta14 M := hδd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδsqrt : δ ≤ (Real.sqrt (2*M))⁻¹ :=
    hδd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hwidth : δ ≤ min 1 (min (delta14 M) ((2*M)^(-(1/2:ℝ)))) := by
    refine le_min (hδd.trans (min_le_left _ _)) (le_min hδ14 ?_)
    have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
    simpa only [Real.rpow_neg (by positivity : 0 ≤ 2*M),
      ← Real.sqrt_eq_rpow] using hδsqrt
  have hFM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M := by
    have hs : fC2Norm t₀ δ F ^ 2 ≤ κ ^ 2 := by
      have := fC2Norm_nonneg t₀ δ F
      nlinarith
    dsimp [M,bigM2]; linarith
  obtain ⟨S, hS, -⟩ := hmap t₀ δ hδ hδ14
  obtain ⟨-, -, hX, hU, hc, -⟩ := hS F hF hFM
  refine ⟨S F,hX,hU,hc.2.2,hc.2.1,hc.1,?_,?_⟩
  · intro α hα hα1 hFH
    have hh := C3xH2_198.c3xH2_classes hΛ hα hα1 hδ hF hFH hκ hFn
      (η := etaJ t₀ δ α 2 F) le_rfl (hδd.trans (hd.2 α hα hα1)) hX
    exact hh.2.2
  · intro hFinfty
    exact Smr207.ggSmr_smooth hΛ hδ (max_le hκ hFn) le_rfl hwidth hFinfty hX

end CriticalCollapse.Gt214
