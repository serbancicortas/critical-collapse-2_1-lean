module

public import CriticalCollapse.Proofs.Upg277.JetInterpolation
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology YClass

/-- Graph node BNC-07/route-interpolation, local difference-quotient
estimate: on a closed interval, a bound on
values and a Lipschitz bound on the derivative control that derivative
by 2 delta/h + M h, including the two endpoints. -/
theorem bnc07_derivative_bound {H h δ M : ℝ} {f f' : ℝ → ℝ}
    (hh : 0 < h) (hhH : h ≤ H/2) (hM : 0 ≤ M)
    (hf : ContinuousOn f (Icc 0 H))
    (hd : ∀ x ∈ Icc 0 H, HasDerivWithinAt f (f' x) (Icc 0 H) x)
    (hb : ∀ x ∈ Icc 0 H, |f x| ≤ δ)
    (hLip : ∀ x ∈ Icc 0 H, ∀ y ∈ Icc 0 H, |f' x-f' y| ≤ M*|x-y|) :
    ∀ x ∈ Icc 0 H, |f' x| ≤ 2*δ/h+M*h := by
  intro x hx
  have local_bound (a b : ℝ) (hab : a < b) (hs : Icc a b ⊆ Icc 0 H)
      (hlen : b-a = h) (hx' : x ∈ Icc a b) : |f' x| ≤ 2*δ/h+M*h := by
    have he := Upg277.c3Upg_top_sup_of_lower_and_holder
      (β := 1) hab (by norm_num) hM (hf.mono hs)
      (fun t ht => (hd t (hs ht)).mono hs)
      (fun t ht => hb t (hs ht))
      (fun t ht s hs' => by simpa using hLip t (hs ht) s (hs hs')) x hx'
    simpa [hlen] using he
  by_cases hxmid : x ≤ H/2
  · apply local_bound x (x+h) (by linarith)
      (fun t ht => ⟨hx.1.trans ht.1, by linarith [ht.2]⟩)
      (by ring) ⟨le_rfl,by linarith⟩
  · apply local_bound (x-h) x (by linarith)
      (fun t ht => ⟨by linarith [ht.1],ht.2.trans hx.2⟩)
      (by ring) ⟨by linarith,le_rfl⟩

/-- Graph node BNC-07/route-interpolation, one derivative upgrade
: uniform convergence to zero and a common
Lipschitz constant for the derivatives imply uniform convergence of
the derivatives on the entire nontrivial closed radial interval. -/
theorem bnc07_derivative_tendsto {H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M)
    {f f' : ℕ → ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 H))
    (hd : ∀ n, ∀ x ∈ Icc 0 H, HasDerivWithinAt (f n) (f' n x) (Icc 0 H) x)
    (hLip : ∀ n, ∀ x ∈ Icc 0 H, ∀ y ∈ Icc 0 H,
      |f' n x-f' n y| ≤ M*|x-y|)
    (he : TendstoUniformlyOn f (fun _ => 0) atTop (Icc 0 H)) :
    TendstoUniformlyOn f' (fun _ => 0) atTop (Icc 0 H) := by
  rw [Metric.tendstoUniformlyOn_iff] at he ⊢
  intro η hη
  let h := min (H/2) (η/(4*(M+1)))
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hhH : h ≤ H/2 := min_le_left _ _
  have hhη : h ≤ η/(4*(M+1)) := min_le_right _ _
  have hMh : M*h ≤ η/4 := by
    have h' := (le_div_iff₀ (show 0 < 4*(M+1) by positivity)).mp hhη
    nlinarith
  have hδ : 0 < h*η/8 := by positivity
  filter_upwards [he (h*η/8) hδ] with n hn x hx
  have hb : ∀ y ∈ Icc 0 H, |f n y| ≤ h*η/8 := by
    intro y hy
    simpa [Real.dist_eq] using (hn y hy).le
  have hbound := bnc07_derivative_bound hh hhH hM (hf n) (hd n) hb (hLip n) x hx
  have hdiv : 2*(h*η/8)/h = η/4 := by field_simp; ring
  rw [hdiv] at hbound
  simp only [Real.dist_eq, zero_sub, abs_neg]
  linarith

/-- Graph node BNC-07/route-interpolation, derivative Lipschitz
bound: the next bounded within-interval
jet gives a Lipschitz bound for each jet of order at most two. -/
theorem bnc07_jet_lipschitz {H M : ℝ} (hH : 0 < H)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 H))
    (hb : ckNorm 3 H f ≤ M) {j : ℕ} (hj : j ≤ 2) :
    ∀ x ∈ Icc 0 H, ∀ y ∈ Icc 0 H,
      |iteratedDerivWithin j f (Icc 0 H) x-
        iteratedDerivWithin j f (Icc 0 H) y| ≤ M*|x-y| := by
  intro x hx y hy
  have hd := hf.differentiableOn_iteratedDerivWithin
    (m := j) (by exact_mod_cast (show j < 3 by omega)) (uniqueDiffOn_Icc hH)
  have h := (convex_Icc (0:ℝ) H).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [← iteratedDerivWithin_succ]
      simpa only [Real.norm_eq_abs] using
        (abs_le_ckNorm hf (show j+1 ≤ 3 by omega) ht).trans hb) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- Graph node BNC-07/route-interpolation:
uniform convergence on [0,H] and a uniform C³ bound imply C²
convergence, with all derivatives taken within that same closed
interval. This form applies to the difference of the family members. -/
theorem bnc07_interpolation_zero {H M : ℝ} (hH : 0 < H)
    {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, ContDiffOn ℝ 3 (f n) (Icc 0 H))
    (hb : ∀ n, ckNorm 3 H (f n) ≤ M)
    (he : TendstoUniformlyOn f (fun _ => 0) atTop (Icc 0 H)) :
    Tendsto (fun n => ckNorm 2 H (f n)) atTop (𝓝 0) := by
  have hM : 0 ≤ M := ckNorm_nonneg.trans (hb 0)
  have hjd (n j : ℕ) (hj : j ≤ 2) (x : ℝ) (hx : x ∈ Icc 0 H) :
      HasDerivWithinAt (iteratedDerivWithin j (f n) (Icc 0 H))
        (iteratedDerivWithin (j+1) (f n) (Icc 0 H) x) (Icc 0 H) x := by
    rw [iteratedDerivWithin_succ]
    exact ((hf n).differentiableOn_iteratedDerivWithin
      (by exact_mod_cast (show j < 3 by omega)) (uniqueDiffOn_Icc hH) x hx).hasDerivWithinAt
  have he₁ : TendstoUniformlyOn
      (fun n => iteratedDerivWithin 1 (f n) (Icc 0 H)) (fun _ => 0) atTop (Icc 0 H) := by
    apply bnc07_derivative_tendsto hH hM (fun n => (hf n).continuousOn)
      (fun n x hx => by simpa using hjd n 0 (by omega) x hx)
      (fun n => bnc07_jet_lipschitz hH (hf n) (hb n) (by omega : 1 ≤ 2)) he
  have he₂ : TendstoUniformlyOn
      (fun n => iteratedDerivWithin 2 (f n) (Icc 0 H)) (fun _ => 0) atTop (Icc 0 H) :=
    bnc07_derivative_tendsto hH hM
      (fun n => (hf n).continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hH))
      (fun n => hjd n 1 (by omega))
      (fun n => bnc07_jet_lipschitz hH (hf n) (hb n) (by omega : 2 ≤ 2)) he₁
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη2 : 0 < η/2 := by positivity
  have h₀ := Metric.tendstoUniformlyOn_iff.mp he (η/2) hη2
  have h₁ := Metric.tendstoUniformlyOn_iff.mp he₁ (η/2) hη2
  have h₂ := Metric.tendstoUniformlyOn_iff.mp he₂ (η/2) hη2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h₀.and (h₁.and h₂))
  refine ⟨N,fun n hn => ?_⟩
  have hnorm : ckNorm 2 H (f n) ≤ η/2 := by
    apply ckNorm_le hη2.le
    intro j hj x hx
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
    · simpa [Real.dist_eq] using ((hN n hn).1 x hx).le
    · simpa [Real.dist_eq] using ((hN n hn).2.1 x hx).le
    · simpa [Real.dist_eq] using ((hN n hn).2.2 x hx).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ckNorm_nonneg]
  linarith

/-- Graph node BNC-07/route-interpolation:
uniform convergence of the data together with their common C³ bound
upgrades to C² convergence on the closed interval. The limit datum
is another member of the source C³ family. -/
theorem bnc07_route_interpolation {H M : ℝ} (hH : 0 < H)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, ContDiffOn ℝ 3 (f n) (Icc 0 H))
    (hg : ContDiffOn ℝ 3 g (Icc 0 H))
    (hb : ∀ n, ckNorm 3 H (f n) ≤ M)
    (he : TendstoUniformlyOn f g atTop (Icc 0 H)) :
    Tendsto (fun n => ckNorm 2 H (f n-g)) atTop (𝓝 0) := by
  have hM : 0 ≤ M := ckNorm_nonneg.trans (hb 0)
  apply bnc07_interpolation_zero (M := M+ckNorm 3 H g) hH (fun n => (hf n).sub hg)
  · intro n
    apply ckNorm_le (add_nonneg hM (ckNorm_nonneg (k := 3) (ℓ := H) (f := g)))
    intro j hj x hx
    change |iteratedDerivWithin j (f n-g) (Icc 0 H) x| ≤ M+ckNorm 3 H g
    rw [iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hH)
      (((hf n).of_le (by exact_mod_cast hj)) x hx)
      ((hg.of_le (by exact_mod_cast hj)) x hx)]
    exact (abs_sub _ _).trans
      (add_le_add ((abs_le_ckNorm (hf n) hj hx).trans (hb n))
        (abs_le_ckNorm hg hj hx))
  · rw [Metric.tendstoUniformlyOn_iff] at he ⊢
    intro δ hδ
    filter_upwards [he δ hδ] with n hn x hx
    simpa [Real.dist_eq, abs_sub_comm] using hn x hx

end CriticalCollapse.BnChainD
