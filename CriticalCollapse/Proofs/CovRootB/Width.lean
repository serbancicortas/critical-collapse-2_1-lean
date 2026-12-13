module

public import CriticalCollapse.Proofs.CovRootB.Kappa
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-KAPPA (COVERING L.270–275), as consumed by COV-CUTm(i):
integrate the uniform within-interval Jacobian bounds. The prescribed common
width lies below half of every renormalized exterior width. Only the outgoing
map's C1 regularity and normalization from P2 are used in addition to the
COV-KAPPA conclusion. -/
theorem covKappa_widths_of_inputs {c kappa CE V0 V6 : ℝ} (outgoing : ℝ → ℝ)
    (hkappa : 0 < kappa) (hCE : 0 < CE) (hV0 : 0 < V0) (hV6 : 0 < V6)
    (hP2_renormalizedCoordinate : ContDiffOn ℝ 1 outgoing (Icc 0 V0) ∧ outgoing 0 = 0)
    (hCOV_KAPPA : ∀ V ∈ Icc 0 V0,
      min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(c^2 + 2)) ≤
        derivWithin outgoing (Icc 0 V0) V ∧
      derivWithin outgoing (Icc 0 V0) V ≤
        max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(c^2 + 2))) :
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(c^2 + 2))
    let k2 := max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(c^2 + 2))
    let Vsharp := min (k1 * V0 / 2) V6
    let Vflat := Vsharp / 2
    0 < k1 ∧ 0 < k2 ∧
    (∀ V ∈ Icc 0 V0, k1 * V ≤ outgoing V ∧ outgoing V ≤ k2 * V) ∧
    0 < Vsharp ∧ Vsharp ≤ V6 ∧ 2 * Vsharp ≤ outgoing V0 ∧
    0 < Vflat ∧ Vflat < Vsharp := by
  dsimp only
  let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(c^2 + 2))
  let k2 := max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(c^2 + 2))
  have hk1 : 0 < k1 := by dsimp [k1]; positivity
  have hk2 : 0 < k2 := by dsimp [k2]; positivity
  have hbound : ∀ V ∈ Icc 0 V0, k1 * V ≤ outgoing V ∧ outgoing V ≤ k2 * V := by
    intro V hV
    rcases hV.1.eq_or_lt with hzero | hpos
    · rw [← hzero, hP2_renormalizedCoordinate.2]
      simp
    · have hcont := hP2_renormalizedCoordinate.1.continuousOn.mono
        (Icc_subset_Icc le_rfl hV.2)
      have hdiff : DifferentiableOn ℝ outgoing (Ioo 0 V) := by
        intro x hx
        exact ((hP2_renormalizedCoordinate.1.contDiffAt
          (Icc_mem_nhds hx.1 (hx.2.trans_le hV.2))).differentiableAt
            (by norm_num)).differentiableWithinAt
      obtain ⟨x, hx, hslope⟩ := exists_deriv_eq_slope outgoing hpos hcont hdiff
      rw [hP2_renormalizedCoordinate.2, sub_zero, sub_zero] at hslope
      have hderiv : derivWithin outgoing (Icc 0 V0) x = deriv outgoing x :=
        derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 (hx.2.trans_le hV.2))
      obtain ⟨hl, hu⟩ := hCOV_KAPPA x ⟨hx.1.le, hx.2.le.trans hV.2⟩
      rw [hderiv, hslope] at hl hu
      exact ⟨(le_div_iff₀ hpos).mp hl, (div_le_iff₀ hpos).mp hu⟩
  have hsharp : 0 < min (k1 * V0 / 2) V6 := lt_min (by positivity) hV6
  refine ⟨hk1, hk2, hbound, hsharp, min_le_right _ _, ?_, by positivity, by linarith⟩
  have hw := min_le_left (k1 * V0 / 2) V6
  have hl := (hbound V0 ⟨hV0.le, le_rfl⟩).1
  linarith

end CriticalCollapse.CovRootB
