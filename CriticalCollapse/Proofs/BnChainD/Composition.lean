module

public import CriticalCollapse.Proofs.BnChainD.Inverse
public import CriticalCollapse.Proofs.BnChainD.UniformAlgebra
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology YClass

/-- Graph node BNC-07, actual composition jet formulas
: the first two derivatives of the
radial composition obey the chain rule on the closed interval,
using only the source C² regularity and within-domain derivatives. -/
theorem bnc07_composition_jets {a b H : ℝ} (hab : a < b) (hH : 0 < H)
    {f ξ : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hξ : ContDiffOn ℝ 2 ξ (Icc 0 H)) (hm : MapsTo ξ (Icc 0 H) (Icc a b)) :
    ∀ ρ ∈ Icc 0 H,
      iteratedDerivWithin 1 (f ∘ ξ) (Icc 0 H) ρ =
        iteratedDerivWithin 1 f (Icc a b) (ξ ρ)*iteratedDerivWithin 1 ξ (Icc 0 H) ρ ∧
      iteratedDerivWithin 2 (f ∘ ξ) (Icc 0 H) ρ =
        iteratedDerivWithin 2 f (Icc a b) (ξ ρ)*(iteratedDerivWithin 1 ξ (Icc 0 H) ρ)^2+
        iteratedDerivWithin 1 f (Icc a b) (ξ ρ)*iteratedDerivWithin 2 ξ (Icc 0 H) ρ := by
  have hI := uniqueDiffOn_Icc hH
  have hS := uniqueDiffOn_Icc hab
  have hdξ (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :=
    (hξ.differentiableOn (by norm_num) ρ hρ).hasDerivWithinAt
  have hd (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :=
    (hf.differentiableOn (by norm_num) (ξ ρ) (hm hρ)).hasDerivWithinAt.comp ρ (hdξ ρ hρ) hm
  have he (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) := (hd ρ hρ).derivWithin (hI ρ hρ)
  intro ρ hρ
  refine ⟨by simpa only [iteratedDerivWithin_one] using he ρ hρ,?_⟩
  have hd' := ((hf.derivWithin hS (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableOn
    one_ne_zero (ξ ρ) (hm hρ)).hasDerivWithinAt.comp ρ (hdξ ρ hρ) hm
  have hdξ' := ((hξ.derivWithin hI (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableOn
    one_ne_zero ρ hρ).hasDerivWithinAt
  have hprod := hd'.mul hdξ'
  have he' := (hprod.congr (fun t ht => he t ht) (he ρ hρ)).derivWithin (hI ρ hρ)
  simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,Function.comp_apply,pow_two,mul_assoc]
    using he'

/-- Graph node BNC-07, C² convergence of radial compositions
: uniform convergence of each source
jet and each inverse jet implies uniform convergence of every jet
of the induced data through order two, at both endpoints. -/
theorem bnc07_composition_c2 {a b H : ℝ} (hab : a < b) (hH : 0 < H)
    {fn ξn : ℕ → ℝ → ℝ} {f ξ : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hξn : ∀ n, ContDiffOn ℝ 2 (ξn n) (Icc 0 H))
    (hξ : ContDiffOn ℝ 2 ξ (Icc 0 H))
    (hmn : ∀ n, MapsTo (ξn n) (Icc 0 H) (Icc a b))
    (hm : MapsTo ξ (Icc 0 H) (Icc a b))
    (hF : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fn n) (Icc a b))
      (iteratedDerivWithin j f (Icc a b)) atTop (Icc a b))
    (hΞ : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (ξn n) (Icc 0 H))
      (iteratedDerivWithin j ξ (Icc 0 H)) atTop (Icc 0 H)) :
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fn n ∘ ξn n) (Icc 0 H))
      (iteratedDerivWithin j (f ∘ ξ) (Icc 0 H)) atTop (Icc 0 H) := by
  have huv := uniqueDiffOn_Icc hab
  have hui := uniqueDiffOn_Icc hH
  have hcomp (j : ℕ) (hj : j ≤ 2) := bnc07_composition_uniform
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) huv))
    (hF j hj) (by simpa only [iteratedDerivWithin_zero] using hΞ 0 (by omega)) hm hmn
  have hboundF (j : ℕ) (hj : j ≤ 2) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ∈ Icc 0 H, |iteratedDerivWithin j f (Icc a b) (ξ ρ)| ≤ M := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) huv).comp hξ.continuousOn hm)
    exact ⟨max B 0,le_max_right _ _,fun ρ hρ => by
      simpa only [← Real.norm_eq_abs,Function.comp_apply] using (hB ρ hρ).trans (le_max_left B 0)⟩
  have hboundΞ (j : ℕ) (hj : j ≤ 2) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ ∈ Icc 0 H, |iteratedDerivWithin j ξ (Icc 0 H) ρ| ≤ M := by
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hξ.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) hui)
    exact ⟨max B 0,le_max_right _ _,fun ρ hρ => by
      simpa only [← Real.norm_eq_abs,Function.comp_apply] using (hB ρ hρ).trans (le_max_left B 0)⟩
  obtain ⟨A,hA,hAb⟩ := hboundF 1 (by omega)
  obtain ⟨B,hB,hBb⟩ := hboundF 2 (by omega)
  obtain ⟨C,hC,hCb⟩ := hboundΞ 1 (by omega)
  obtain ⟨D,hD,hDb⟩ := hboundΞ 2 (by omega)
  have hfirst := bnc07_uniform_product hA hC hAb hCb (hcomp 1 (by omega)) (hΞ 1 (by omega))
  have hsq := bnc07_uniform_product hC hC hCb hCb (hΞ 1 (by omega)) (hΞ 1 (by omega))
  have hsqBound (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :
      |iteratedDerivWithin 1 ξ (Icc 0 H) ρ*iteratedDerivWithin 1 ξ (Icc 0 H) ρ| ≤ C*C := by
    rw [abs_mul]
    exact mul_le_mul (hCb ρ hρ) (hCb ρ hρ) (abs_nonneg _) hC
  have hsecond := (bnc07_uniform_product hB (mul_nonneg hC hC) hBb hsqBound
      (hcomp 2 (by omega)) hsq).add
    (bnc07_uniform_product hA hD hAb hDb (hcomp 1 (by omega)) (hΞ 2 (by omega)))
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · simpa only [iteratedDerivWithin_zero,Function.comp_def] using hcomp 0 (by omega)
  · apply (hfirst.congr (Eventually.of_forall (fun n ρ hρ => ?_))).congr_right (fun ρ hρ => ?_)
    · exact (bnc07_composition_jets hab hH (hfn n) (hξn n) (hmn n) ρ hρ).1.symm
    · exact (bnc07_composition_jets hab hH hf hξ hm ρ hρ).1.symm
  · apply (hsecond.congr (Eventually.of_forall (fun n ρ hρ => ?_))).congr_right (fun ρ hρ => ?_)
    · simpa only [Pi.add_apply,pow_two,mul_assoc] using
        (bnc07_composition_jets hab hH (hfn n) (hξn n) (hmn n) ρ hρ).2.symm
    · simpa only [Pi.add_apply,pow_two,mul_assoc] using
        (bnc07_composition_jets hab hH hf hξ hm ρ hρ).2.symm

/-- Graph node BNC-07, passage from uniform within-jets to the
source C² norm: convergence of the three
closed-interval jets is exactly convergence in the data C² norm. -/
theorem bnc07_ckNorm_of_uniform_jets {H : ℝ} (hH : 0 < H)
    {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Icc 0 H))
    (hf : ContDiffOn ℝ 2 f (Icc 0 H))
    (hconv : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fn n) (Icc 0 H))
      (iteratedDerivWithin j f (Icc 0 H)) atTop (Icc 0 H)) :
    Tendsto (fun n => ckNorm 2 H (fn n-f)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h₀ := Metric.tendstoUniformlyOn_iff.mp (hconv 0 (by omega)) (ε/2) (by positivity)
  have h₁ := Metric.tendstoUniformlyOn_iff.mp (hconv 1 (by omega)) (ε/2) (by positivity)
  have h₂ := Metric.tendstoUniformlyOn_iff.mp (hconv 2 (by omega)) (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h₀.and (h₁.and h₂))
  refine ⟨N,fun n hn => ?_⟩
  have hb : ckNorm 2 H (fn n-f) ≤ ε/2 := by
    apply ckNorm_le (by positivity)
    intro j hj x hx
    change |iteratedDerivWithin j (fn n-f) (Icc 0 H) x| ≤ ε/2
    rw [iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hH)
      (((hfn n).of_le (by exact_mod_cast hj)) x hx)
      ((hf.of_le (by exact_mod_cast hj)) x hx)]
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
    · simpa only [Real.dist_eq,abs_sub_comm] using ((hN n hn).1 x hx).le
    · simpa only [Real.dist_eq,abs_sub_comm] using ((hN n hn).2.1 x hx).le
    · simpa only [Real.dist_eq,abs_sub_comm] using ((hN n hn).2.2 x hx).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ckNorm_nonneg]
  linarith

end CriticalCollapse.BnChainD
