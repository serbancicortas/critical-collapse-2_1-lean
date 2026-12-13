module

public import CriticalCollapse.Proofs.Bnc293.CkAlgebra

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology YClass

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
C^k convergence gives a common eventual norm bound. -/
theorem bnc09RpLoc_norm_bound_eventually {H : ℝ} (hH : 0 < H) {k : ℕ}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ k (f n) (Icc 0 H))
    (hg : ContDiffOn ℝ k g (Icc 0 H))
    (he : Tendsto (fun n => ckNorm k H (f n-g)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ckNorm k H (f n) ≤ ckNorm k H g+1 := by
  have hb : ∀ᶠ n in atTop, ckNorm k H (f n-g) < 1 :=
    he.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hf,hb] with n hn he
  have ht := bnc09RpLoc_ckNorm_add hH (hn.sub hg) hg
  change ckNorm k H (f n-g+g) ≤ ckNorm k H (f n-g)+ckNorm k H g at ht
  rw [sub_add_cancel] at ht
  linarith

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
products preserve C^k convergence on the closed cone interval. -/
theorem bnc09RpLoc_product_tendsto {H : ℝ} (hH : 0 < H) {k : ℕ}
    {f g : ℕ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ k (f n) (Icc 0 H))
    (hg : ∀ᶠ n in atTop, ContDiffOn ℝ k (g n) (Icc 0 H))
    (hf₀ : ContDiffOn ℝ k f₀ (Icc 0 H)) (hg₀ : ContDiffOn ℝ k g₀ (Icc 0 H))
    (hfe : Tendsto (fun n => ckNorm k H (f n-f₀)) atTop (𝓝 0))
    (hge : Tendsto (fun n => ckNorm k H (g n-g₀)) atTop (𝓝 0)) :
    Tendsto (fun n => ckNorm k H (f n*g n-f₀*g₀)) atTop (𝓝 0) := by
  have hgb := bnc09RpLoc_norm_bound_eventually hH hg hg₀ hge
  have hb : ∀ᶠ n in atTop, ckNorm k H (f n*g n-f₀*g₀) ≤
      (2 : ℝ)^k*(ckNorm k H (f n-f₀)*(ckNorm k H g₀+1)+ckNorm k H f₀*ckNorm k H (g n-g₀)) := by
    filter_upwards [hf,hg,hgb] with n hfn hgn hgbn
    apply (bnc09RpLoc_ckNorm_mul_sub hH hfn hf₀ hgn hg₀).trans
    gcongr
    exact ckNorm_nonneg
  apply squeeze_zero' (Eventually.of_forall (fun n => ckNorm_nonneg)) hb
  simpa using tendsto_const_nhds.mul
    ((hfe.mul_const (ckNorm k H g₀+1)).add (hge.const_mul (ckNorm k H f₀)))

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the reciprocal map preserves C^k convergence under the source slope lower
bound. Its jet estimates are supplied by the landed reciprocal theorem. -/
theorem bnc09RpLoc_reciprocal_tendsto {H : ℝ} (hH : 0 < H) {k : ℕ}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ k (f n) (Icc 0 H))
    (hg : ContDiffOn ℝ k g (Icc 0 H))
    (hfl : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 H, 1/4 ≤ f n x)
    (hgl : ∀ x ∈ Icc 0 H, 1/4 ≤ g x)
    (he : Tendsto (fun n => ckNorm k H (f n-g)) atTop (𝓝 0)) :
    Tendsto (fun n => ckNorm k H (fun x => (f n x)⁻¹-(g x)⁻¹)) atTop (𝓝 0) := by
  let C : ℝ := max 1 (ckNorm k H g+1)
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨A,hA,hpair⟩ := bnc09RpLoc_reciprocal_pair k C hC
  have hfb := bnc09RpLoc_norm_bound_eventually hH hf hg he
  have hb : ∀ᶠ n in atTop,
      ckNorm k H (fun x => (f n x)⁻¹-(g x)⁻¹) ≤ A*ckNorm k H (f n-g) := by
    filter_upwards [hf,hfl,hfb] with n hn hl hbn
    exact (hpair hH (f n) g hn hg hl hgl
      (hbn.trans (le_max_right _ _))
      ((by linarith : ckNorm k H g ≤ ckNorm k H g+1).trans (le_max_right _ _))).2.2
  apply squeeze_zero' (Eventually.of_forall (fun n => ckNorm_nonneg)) hb
  simpa using he.const_mul A

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the strict 3/8 reference slope margin yields the required eventual 1/4 bound. -/
theorem bnc09RpLoc_slope_eventually {H : ℝ} {k : ℕ}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ k (f n) (Icc 0 H))
    (hg : ContDiffOn ℝ k g (Icc 0 H))
    (hgl : ∀ x ∈ Icc 0 H, 3/8 ≤ g x)
    (he : Tendsto (fun n => ckNorm k H (f n-g)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc 0 H, 1/4 ≤ f n x := by
  have hb : ∀ᶠ n in atTop, ckNorm k H (f n-g) < 1/8 :=
    he.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/8))
  filter_upwards [hf,hb] with n hn hbn x hx
  have hp := abs_le_ckNorm (hn.sub hg) (show 0 ≤ k from Nat.zero_le _) hx
  simp only [iteratedDerivWithin_zero] at hp
  change |f n x-g x| ≤ ckNorm k H (f n-g) at hp
  have hlo := (abs_le.mp hp).1
  linarith [hgl x hx]

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
within-interval differentiation is bounded between the source C^k norms. -/
theorem bnc09RpLoc_ckNorm_deriv {H : ℝ} (_hH : 0 < H) {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (k+1 : ℕ) f (Icc 0 H)) :
    ckNorm k H (derivWithin f (Icc 0 H)) ≤ ckNorm (k+1) H f := by
  apply ckNorm_le ckNorm_nonneg
  intro j hj x hx
  rw [← iteratedDerivWithin_succ']
  exact abs_le_ckNorm hf (by omega) hx

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the differentiated data converge in the one-order-lower source norm. -/
theorem bnc09RpLoc_derivative_tendsto {H : ℝ} (hH : 0 < H) {k : ℕ}
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ (k+1 : ℕ) (f n) (Icc 0 H))
    (hg : ContDiffOn ℝ (k+1 : ℕ) g (Icc 0 H))
    (he : Tendsto (fun n => ckNorm (k+1) H (f n-g)) atTop (𝓝 0)) :
    Tendsto (fun n => ckNorm k H
      (fun x => derivWithin (f n) (Icc 0 H) x-derivWithin g (Icc 0 H) x)) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, ckNorm k H
      (fun x => derivWithin (f n) (Icc 0 H) x-derivWithin g (Icc 0 H) x) ≤
      ckNorm (k+1) H (f n-g) := by
    filter_upwards [hf] with n hn
    have hd : EqOn (fun x => derivWithin (f n) (Icc 0 H) x-derivWithin g (Icc 0 H) x)
        (derivWithin (f n-g) (Icc 0 H)) (Icc 0 H) := by
      intro x hx
      exact (derivWithin_sub (hn.differentiableOn (by simp) x hx)
        (hg.differentiableOn (by simp) x hx)).symm
    rw [bnc09RpLoc_ckNorm_congr hd]
    exact bnc09RpLoc_ckNorm_deriv hH (hn.sub hg)
  exact squeeze_zero' (Eventually.of_forall (fun n => ckNorm_nonneg)) hb he

end CriticalCollapse.Bnc293
