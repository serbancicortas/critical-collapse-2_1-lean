module

public import CriticalCollapse.Proofs.BnChainD.InverseConvergence
public import CriticalCollapse.Proofs.BnChainD.Composition

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology YClass

/-- Graph node BNC-07, direct analytic route
: C² convergence of radius/scalar on
the common compact segment gives C² convergence of the actual
radial inverses and the induced scalar data on the closed radius
interval. The source margin chooses this interval inside the cone. -/
theorem bnc07_equal_radius_c2 {a b H c : ℝ} (hab : a < b) (hH : 0 < H) (hc : 0 < c)
    {rn φn ξn : ℕ → ℝ → ℝ} {r φ ξ : ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 2 (rn n) (Icc a b))
    (hr : ContDiffOn ℝ 2 r (Icc a b))
    (hφn : ∀ n, ContDiffOn ℝ 2 (φn n) (Icc a b))
    (hφ : ContDiffOn ℝ 2 φ (Icc a b))
    (hξn : ∀ n, ContDiffOn ℝ 2 (ξn n) (Icc 0 H))
    (hξ : ContDiffOn ℝ 2 ξ (Icc 0 H))
    (hmn : ∀ n, MapsTo (ξn n) (Icc 0 H) (Icc a b))
    (hm : MapsTo ξ (Icc 0 H) (Icc a b))
    (hen : ∀ n, ∀ ρ ∈ Icc 0 H, rn n (ξn n ρ)=ρ)
    (he : ∀ ρ ∈ Icc 0 H, r (ξ ρ)=ρ)
    (hlown : ∀ n, ∀ x ∈ Icc a b, c ≤ derivWithin (rn n) (Icc a b) x)
    (hlow : ∀ x ∈ Icc a b, c ≤ derivWithin r (Icc a b) x)
    (hconvR : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (rn n) (Icc a b))
      (iteratedDerivWithin j r (Icc a b)) atTop (Icc a b))
    (hconvφ : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (φn n) (Icc a b))
      (iteratedDerivWithin j φ (Icc a b)) atTop (Icc a b)) :
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (ξn n) (Icc 0 H))
      (iteratedDerivWithin j ξ (Icc 0 H)) atTop (Icc 0 H)) ∧
    Tendsto (fun n => ckNorm 2 H (φn n ∘ ξn n-φ ∘ ξ)) atTop (𝓝 0) := by
  have hInv := bnc07_inverse_c2 hab hH hc hrn hr hξn hξ hmn hm hen he hlown hlow hconvR
  refine ⟨hInv,?_⟩
  apply bnc07_ckNorm_of_uniform_jets hH
    (fun n => (hφn n).comp (hξn n) (hmn n)) (hφ.comp hξ hm)
  exact bnc07_composition_c2 hab hH hφn hφ hξn hξ hmn hm hconvφ hInv

/-- Graph node BNC-07, removal of a finite prefix
: uniform convergence on a fixed
set is unaffected by finitely many early sequence indices, before
the moving domains contain the data segment. -/
theorem bnc07_uniform_tail_iff {X E : Type*} [PseudoMetricSpace E]
    {I : Set X} {f : ℕ → X → E} {g : X → E} (N : ℕ) :
    TendstoUniformlyOn (fun n => f (n+N)) g atTop I ↔
      TendstoUniformlyOn f g atTop I := by
  simp only [Metric.tendstoUniformlyOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨K,hK⟩ := eventually_atTop.mp (h ε hε)
    refine eventually_atTop.mpr ⟨K+N,fun n hn x hx => ?_⟩
    have hm : n-N+N=n := Nat.sub_add_cancel (by omega)
    simpa only [hm] using hK (n-N) (by omega) x hx
  · intro h ε hε
    exact (tendsto_add_atTop_nat N).eventually (h ε hε)

/-- Graph node BNC-07, source quantifier form of the direct
analytic route: the regularity,
positive slopes and inverse-domain inclusion need hold only for
sufficiently large indices, exactly as supplied by compactness
and the fixed positive margin. No early-index uniformity is added. -/
theorem bnc07_equal_radius_eventually {a b H c : ℝ}
    (hab : a < b) (hH : 0 < H) (hc : 0 < c)
    {rn φn ξn : ℕ → ℝ → ℝ} {r φ ξ : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Icc a b)) (hφ : ContDiffOn ℝ 2 φ (Icc a b))
    (hξ : ContDiffOn ℝ 2 ξ (Icc 0 H)) (hm : MapsTo ξ (Icc 0 H) (Icc a b))
    (he : ∀ ρ ∈ Icc 0 H, r (ξ ρ)=ρ)
    (hlow : ∀ x ∈ Icc a b, c ≤ derivWithin r (Icc a b) x)
    (hreg : ∀ᶠ n in atTop,
      ContDiffOn ℝ 2 (rn n) (Icc a b) ∧ ContDiffOn ℝ 2 (φn n) (Icc a b) ∧
      ContDiffOn ℝ 2 (ξn n) (Icc 0 H) ∧ MapsTo (ξn n) (Icc 0 H) (Icc a b) ∧
      (∀ ρ ∈ Icc 0 H, rn n (ξn n ρ)=ρ) ∧
      ∀ x ∈ Icc a b, c ≤ derivWithin (rn n) (Icc a b) x)
    (hconvR : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (rn n) (Icc a b))
      (iteratedDerivWithin j r (Icc a b)) atTop (Icc a b))
    (hconvφ : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (φn n) (Icc a b))
      (iteratedDerivWithin j φ (Icc a b)) atTop (Icc a b)) :
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (ξn n) (Icc 0 H))
      (iteratedDerivWithin j ξ (Icc 0 H)) atTop (Icc 0 H)) ∧
    Tendsto (fun n => ckNorm 2 H (φn n ∘ ξn n-φ ∘ ξ)) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hreg
  have hshift (n : ℕ) := hN (n+N) (by omega)
  obtain ⟨hInv,hData⟩ := bnc07_equal_radius_c2 hab hH hc
    (fun n => (hshift n).1) hr (fun n => (hshift n).2.1) hφ
    (fun n => (hshift n).2.2.1) hξ (fun n => (hshift n).2.2.2.1) hm
    (fun n => (hshift n).2.2.2.2.1) he (fun n => (hshift n).2.2.2.2.2) hlow
    (fun j hj => (bnc07_uniform_tail_iff N).mpr (hconvR j hj))
    (fun j hj => (bnc07_uniform_tail_iff N).mpr (hconvφ j hj))
  exact ⟨fun j hj => (bnc07_uniform_tail_iff N).mp (hInv j hj),
    (tendsto_add_atTop_iff_nat N).mp hData⟩

end CriticalCollapse.BnChainD
