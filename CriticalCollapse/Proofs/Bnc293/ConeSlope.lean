module

public import CriticalCollapse.Proofs.Bnc293.ApproxConvergence

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set YClass

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the source vertex slope 1/2 and a C² bound give a strict 3/8 slope margin
on a width selected from the data bound. This is the margin needed to
deduce the eventual 1/4 lower bound for the cutoff radius. -/
theorem bnc09RpLoc_reference_slope {H K : ℝ} (hH : 0 < H) (hK : 0 ≤ K)
    (hwidth : H ≤ 1/(8*(K+1))) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (Icc 0 H)) (hrK : ckNorm 4 H r ≤ K)
    (hvertex : derivWithin r (Icc 0 H) 0 = 1/2) :
    ∀ y ∈ Icc 0 H, 3/8 ≤ derivWithin r (Icc 0 H) y := by
  have hI := uniqueDiffOn_Icc hH
  have hd : ContDiffOn ℝ 1 (derivWithin r (Icc 0 H)) (Icc 0 H) :=
    hr.derivWithin hI (by norm_num)
  have hbound : ∀ x ∈ Icc 0 H,
      |derivWithin (derivWithin r (Icc 0 H)) (Icc 0 H) x| ≤ K := by
    intro x hx
    have he := (abs_le_ckNorm hr (show 2 ≤ 4 by decide) hx).trans hrK
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_one,iteratedDerivWithin_zero] using he
  have hKH : K*H ≤ 1/8 := by
    have he := (le_div_iff₀ (by positivity : 0 < 8*(K+1))).1 hwidth
    nlinarith
  intro y hy
  have he := (convex_Icc (0 : ℝ) H).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd.differentiableOn one_ne_zero x hx).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hbound x hx)
    (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩) hy
  simp only [Real.norm_eq_abs,hvertex,sub_zero,abs_of_nonneg hy.1] at he
  have hKy : K*y ≤ 1/8 := (mul_le_mul_of_nonneg_left hy.2 hK).trans hKH
  linarith [(abs_le.mp he).1]

end CriticalCollapse.Bnc293
