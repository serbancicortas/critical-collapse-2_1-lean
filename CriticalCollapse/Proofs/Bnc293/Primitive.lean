module

public import CriticalCollapse.Proofs.Bnc293.CkAlgebra

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology YClass
open scoped Interval

/-- Integrating the Raychaudhuri source from the normalized vertex,
: the logarithmic lapse has value zero at y=0. -/
noncomputable def conePrimitive (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in (0 : ℝ)..y, f x

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the integral primitive has the correct within-interval derivative, including
both endpoints of the closed cone segment. -/
theorem bnc09RpLoc_primitive_deriv {H : ℝ} (hH : 0 < H) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 H)) {y : ℝ} (hy : y ∈ Icc 0 H) :
    HasDerivWithinAt (conePrimitive f) (f y) (Icc 0 H) y := by
  let : Fact (y ∈ Icc (0 : ℝ) H) := ⟨hy⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right
    (s := Icc 0 H) (t := Icc 0 H)
    ((hf.mono (uIcc_subset_Icc (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩) hy)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y)
    (hf y hy)

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
integrating a C^k Raychaudhuri source produces a C^(k+1) log-lapse
on the closed interval, with no global regularity assumption. -/
theorem bnc09RpLoc_primitive_regular {H : ℝ} (hH : 0 < H) {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 H)) :
    ContDiffOn ℝ (k+1 : ℕ) (conePrimitive f) (Icc 0 H) := by
  have hd (y : ℝ) (hy : y ∈ Icc 0 H) := bnc09RpLoc_primitive_deriv hH hf.continuousOn hy
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hH)]
  refine ⟨fun y hy => (hd y hy).differentiableWithinAt,by simp,?_⟩
  exact hf.congr (fun y hy => (hd y hy).derivWithin (uniqueDiffOn_Icc hH y hy))

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the primitive gains one derivative with norm bound max(H,1). -/
theorem bnc09RpLoc_primitive_bound {H : ℝ} (hH : 0 < H) {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 H)) :
    ckNorm (k+1) H (conePrimitive f) ≤ max H 1*ckNorm k H f := by
  apply ckNorm_le (mul_nonneg (le_trans (by norm_num : (0:ℝ)≤1) (le_max_right _ _)) ckNorm_nonneg)
  intro j hj y hy
  cases j with
  | zero =>
    have hF : ∀ x ∈ Icc 0 H, |f x| ≤ ckNorm k H f := by
      intro x hx
      exact abs_le_ckNorm hf (show 0 ≤ k from Nat.zero_le _) hx
    have he := (convex_Icc (0 : ℝ) H).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => bnc09RpLoc_primitive_deriv hH hf.continuousOn hx)
      (fun x hx => by simpa only [Real.norm_eq_abs] using (hF x hx))
      (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩) hy
    have hz : conePrimitive f 0 = 0 := by simp [conePrimitive]
    have hv : |conePrimitive f y| ≤ ckNorm k H f*y := by
      simpa only [Real.norm_eq_abs,hz,sub_zero,abs_of_nonneg hy.1] using he
    change |conePrimitive f y| ≤ max H 1*ckNorm k H f
    have hn : 0 ≤ ckNorm k H f := ckNorm_nonneg
    have hyM : y ≤ max H 1 := hy.2.trans (le_max_left _ _)
    nlinarith
  | succ j =>
    have hd : EqOn (derivWithin (conePrimitive f) (Icc 0 H)) f (Icc 0 H) :=
      fun x hx => (bnc09RpLoc_primitive_deriv hH hf.continuousOn hx).derivWithin
        (uniqueDiffOn_Icc hH x hx)
    rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hd hy]
    exact (abs_le_ckNorm hf (by omega) hy).trans
      (le_mul_of_one_le_left ckNorm_nonneg (le_max_right H 1))

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
integrating convergent Raychaudhuri sources gives the required one-order
higher convergence of the normalized log-lapses. -/
theorem bnc09RpLoc_primitive_tendsto {H : ℝ} (hH : 0 < H) {k : ℕ}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ k (f n) (Icc 0 H))
    (hg : ContDiffOn ℝ k g (Icc 0 H))
    (he : Tendsto (fun n => ckNorm k H (f n-g)) atTop (𝓝 0)) :
    Tendsto (fun n => ckNorm (k+1) H (conePrimitive (f n)-conePrimitive g)) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, ckNorm (k+1) H (conePrimitive (f n)-conePrimitive g) ≤
      max H 1*ckNorm k H (f n-g) := by
    filter_upwards [hf] with n hn
    have hcongr : EqOn (conePrimitive (f n)-conePrimitive g) (conePrimitive (f n-g)) (Icc 0 H) := by
      intro x hx
      have hs := uIcc_subset_Icc (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩) hx
      exact (intervalIntegral.integral_sub (hn.continuousOn.mono hs |>.intervalIntegrable)
        (hg.continuousOn.mono hs |>.intervalIntegrable)).symm
    rw [bnc09RpLoc_ckNorm_congr hcongr]
    exact bnc09RpLoc_primitive_bound hH (hn.sub hg)
  apply squeeze_zero' (Eventually.of_forall (fun n => ckNorm_nonneg)) hb
  simpa using he.const_mul (max H 1)

end CriticalCollapse.Bnc293
