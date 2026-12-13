module

public import CriticalCollapse.Proofs.Core239.Constants

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology YClass GAb1

/-- Graph node GT-CT-CORE, A-FP:
the low trace norm dominates each value on its domain. -/
theorem abs_le_sourceNorm {β δ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 δ)) {x : ℝ} (hx : x ∈ Icc 0 δ) :
    |f x| ≤ sourceC1HolderNorm β δ f := by
  have ha := abs_le_supNorm (j := 0) hf (by omega) hx
  simp only [iteratedDerivWithin_zero] at ha
  unfold sourceC1HolderNorm sourceC1Norm
  linarith [supNorm_nonneg (ℓ := δ) (F := derivWithin f (Icc 0 δ)),
    Inv216.norm_two_nonneg_holder (γ := β) (δ := δ) (G := derivWithin f (Icc 0 δ))]

/-- Graph node GT-CT-CORE, A-FP:
C² convergence implies convergence in the source C¹,β norm for β≤1
on intervals of length at most one. The estimate uses only within derivatives. -/
theorem sourceNorm_le_three {β δ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (_hβ : 0 ≤ β) (hβ1 : β ≤ 1) (he : 0 ≤ e) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 δ))
    (hb : ∀ j, j ≤ 2 → ∀ x, x ∈ Icc 0 δ →
      |iteratedDerivWithin j f (Icc 0 δ) x| ≤ e) :
    sourceC1HolderNorm β δ f ≤ 3 * e := by
  have hs0 : supNorm δ f ≤ e := by
    apply Real.sSup_le _ he
    rintro r ⟨x, hx, rfl⟩
    simpa using hb 0 (by omega) x hx
  have hs1 : supNorm δ (derivWithin f (Icc 0 δ)) ≤ e := by
    apply Real.sSup_le _ he
    rintro r ⟨x, hx, rfl⟩
    simpa only [iteratedDerivWithin_one] using hb 1 (by omega) x hx
  have hsH : holderSemi β δ (derivWithin f (Icc 0 δ)) ≤ e := by
    apply Real.sSup_le _ he
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hp β)]
    have hd := hf.derivWithin (uniqueDiffOn_Icc hδ) (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := e)
      (fun z hz => (hd.differentiableOn one_ne_zero z hz).hasDerivWithinAt)
      (fun z hz => by
        simpa [iteratedDerivWithin_succ] using hb 2 le_rfl z hz)
      (convex_Icc (0 : ℝ) δ) hy hx
    have hp1 : |x - y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hpβ : |x - y| ≤ |x - y| ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hp1 hβ1
    have hm' : |derivWithin f (Icc 0 δ) x - derivWithin f (Icc 0 δ) y| ≤ e * |x - y| :=
      by simpa only [Real.norm_eq_abs] using hm
    exact hm'.trans (mul_le_mul_of_nonneg_left hpβ he)
  unfold sourceC1HolderNorm sourceC1Norm
  linarith

/-- Graph node GT-CT-CORE, A-FP: uniform jet
convergence through order two gives convergence in the contraction norm. -/
theorem sourceNorm_tendsto {β δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfs : ∀ n, ContDiffOn ℝ 2 (fs n) (Icc 0 δ))
    (hf : ContDiffOn ℝ 2 f (Icc 0 δ))
    (hl : ∀ j, j ≤ 2 → TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fs n) (Icc 0 δ))
      (iteratedDerivWithin j f (Icc 0 δ)) atTop (Icc 0 δ)) :
    Tendsto (fun n => sourceC1HolderNorm β δ (fun x => fs n x - f x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h0 := Metric.tendstoUniformlyOn_iff.mp (hl 0 (by omega)) (ε / 4) (by positivity)
  have h1 := Metric.tendstoUniformlyOn_iff.mp (hl 1 (by omega)) (ε / 4) (by positivity)
  have h2 := Metric.tendstoUniformlyOn_iff.mp (hl 2 (by omega)) (ε / 4) (by positivity)
  filter_upwards [h0, h1, h2] with n hn0 hn1 hn2
  have hb : ∀ j, j ≤ 2 → ∀ x, x ∈ Icc 0 δ →
      |iteratedDerivWithin j (fun x => fs n x - f x) (Icc 0 δ) x| ≤ ε / 4 := by
    intro j hj x hx
    change |iteratedDerivWithin j (fs n - f) (Icc 0 δ) x| ≤ ε / 4
    rw [iteratedDerivWithin_sub (n := j) hx (uniqueDiffOn_Icc hδ)
      ((hfs n).of_le (by exact_mod_cast hj) x hx) (hf.of_le (by exact_mod_cast hj) x hx)]
    have hh : dist (iteratedDerivWithin j (fs n) (Icc 0 δ) x)
        (iteratedDerivWithin j f (Icc 0 δ) x) < ε / 4 := by
      interval_cases j
      · simpa only [dist_comm] using hn0 x hx
      · simpa only [dist_comm] using hn1 x hx
      · simpa only [dist_comm] using hn2 x hx
    simpa only [Real.dist_eq] using hh.le
  have hbound := sourceNorm_le_three hδ hδ1 hβ hβ1 (by positivity : 0 ≤ ε / 4)
    ((hfs n).sub hf) hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Ctr220.sourceC1HolderNorm_nonneg]
  linarith

end CriticalCollapse.Core239
