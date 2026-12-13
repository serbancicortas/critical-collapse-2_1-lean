module

public import CriticalCollapse.Proofs.NonColl.IncomingInteriorRange

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- Graph node P:main-noncollapsing-proposition, upper incoming pairing
(TeX L.2399 and Frz6 M4). The strip radial-width bound and the zero-ray
radius comparison keep its lower endpoint above the start of background
Region II. The exterior endpoint comparison keeps the upper endpoint
below the common old-V cutoff. Both margins hold on one epsilon interval. -/
theorem mainNoncollapsingProposition_upperPartners_of_stripWidth
    {vCurve V₀ Vsharp δ C M : ℝ} {R₀ : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hCurve : vCurve < 0) (hVsharp : 0 < Vsharp) (hV₀ : Vsharp < V₀)
    (hδ : 0 < δ) (hC : 0 < C) (hM : 0 ≤ M)
    (hR₀ : StrictMonoOn R₀ (Icc vCurve V₀)) (hReg : ContinuousOn R₀ (Icc vCurve V₀))
    (hStrip : ∀ ε ∈ Ioo 0 δ, s ε ≤ 0 ∧ MonotoneOn (R ε) (Icc (s ε) Vsharp) ∧
      R ε 0 - R ε (s ε) ≤ M * ε)
    (hRadius : ∀ ε ∈ Ioo 0 δ, ∀ W ∈ Icc 0 Vsharp, |R ε W - R₀ W| ≤ C * ε) :
    ∃ ε₀ > 0, ε₀ ≤ δ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ W ∈ Icc (s ε) Vsharp,
      ∃! V, V ∈ Ioo vCurve V₀ ∧ R ε W = R₀ V := by
  have hWidth : vCurve < V₀ := hCurve.trans (hVsharp.trans hV₀)
  have hz : (0 : ℝ) ∈ Icc vCurve V₀ := ⟨hCurve.le,(hVsharp.trans hV₀).le⟩
  have hL : 0 < R₀ 0 - R₀ vCurve :=
    sub_pos.mpr (hR₀ ⟨le_rfl,hWidth.le⟩ hz hCurve)
  have hU : 0 < R₀ V₀ - R₀ Vsharp :=
    sub_pos.mpr (hR₀ ⟨(hCurve.trans hVsharp).le,hV₀.le⟩ ⟨hWidth.le,le_rfl⟩ hV₀)
  let gap := min (R₀ 0 - R₀ vCurve) (R₀ V₀ - R₀ Vsharp)
  have hTotal : 0 < C + M := add_pos_of_pos_of_nonneg hC hM
  let ε₀ := min δ (gap / (C + M))
  refine ⟨ε₀,lt_min hδ (div_pos (lt_min hL hU) hTotal),min_le_left _ _,?_⟩
  intro ε hε W hW
  have hε' : ε ∈ Ioo 0 δ := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hs,hMono,hWidthE⟩ := hStrip ε hε'
  have hBudget : (C + M) * ε < gap := by
    rw [mul_comm]
    exact (lt_div_iff₀ hTotal).mp (hε.2.trans_le (min_le_right _ _))
  have hLeft := hBudget.trans_le (min_le_left (R₀ 0 - R₀ vCurve) (R₀ V₀ - R₀ Vsharp))
  have hRight := hBudget.trans_le (min_le_right (R₀ 0 - R₀ vCurve) (R₀ V₀ - R₀ Vsharp))
  have hsV := hs.trans hVsharp.le
  have hlo := hMono ⟨le_rfl,hsV⟩ hW hW.1
  have hhi := hMono hW ⟨hsV,le_rfl⟩ hW.2
  have hErr₀ := (abs_le.mp (hRadius ε hε' 0 ⟨le_rfl,hVsharp.le⟩)).1
  have hErr₁ := (abs_le.mp (hRadius ε hε' Vsharp ⟨hVsharp.le,le_rfl⟩)).2
  have hBetween : R ε W ∈ Ioo (R₀ vCurve) (R₀ V₀) :=
    ⟨by linarith only [hWidthE,hLeft,hlo,hErr₀],
      by linarith only [hhi,hErr₁,hRight,mul_nonneg hM hε.1.le]⟩
  have hImage := hReg.image_Icc_of_monotoneOn hWidth.le hR₀.monotoneOn
  obtain ⟨V,hV,hEq⟩ := hImage.symm ▸ (Ioo_subset_Icc_self hBetween)
  have hV' : V ∈ Ioo vCurve V₀ := by
    refine ⟨hV.1.lt_of_ne ?_,hV.2.lt_of_ne ?_⟩
    · rintro rfl
      exact hBetween.1.ne hEq
    · rintro rfl
      exact hBetween.2.ne hEq.symm
  exact ⟨V,⟨hV',hEq.symm⟩,fun V' hV'' =>
    hR₀.injOn (Ioo_subset_Icc_self hV''.1) hV (hV''.2.symm.trans hEq.symm)⟩

end CriticalCollapse.NonColl
