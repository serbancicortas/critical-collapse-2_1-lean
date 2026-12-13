module

public import CriticalCollapse.Proofs.C3Fwd.JointLimit
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-CONV, compact jet bound (P52-GAPS L249,L270):
a classical Cn reference field has one finite bound for all its actual
within-domain Frechet jets through order n on a compact carrier. -/
theorem p53gConv_compact_jet_bound (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} (hS : IsCompact S) (hU : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ n f S) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j ≤ n, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ j f S x‖ ≤ L := by
  induction n with
  | zero =>
    obtain ⟨L,hL⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max 1 L,le_max_left _ _,?_⟩
    intro j hj x hx
    have hj0 : j=0 := by omega
    subst j
    rw [norm_iteratedFDerivWithin_zero]
    exact (hL x hx).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨L,hL,hb⟩ := ih (hf.of_le (by exact_mod_cast (Nat.le_succ n)))
    obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn
      (hf.continuousOn_iteratedFDerivWithin (m := n+1) le_rfl hU)
    refine ⟨max L R,hL.trans (le_max_left _ _),?_⟩
    intro j hj x hx
    by_cases hjn : j ≤ n
    · exact (hb j hjn x hx).trans (le_max_left _ _)
    have hjtop : j=n+1 := by omega
    subst j
    exact (hR x hx).trans (le_max_right _ _)

/-- Graph node P53G-CONV, compact uniform bounds from the Cauchy step
(P52-GAPS L249,L268): the member at epsilon_0 supplies a reference bound
for every full Frechet jet. Thus the qualitative Cauchy induction itself
supplies C1's absolute bounds, with constants allowed to depend on the
reference field and epsilon_0. No separate bound hypothesis is needed. -/
theorem p53gConv_compact_family_jet_bound (n : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {ε₀ C χ : ℝ} {F : ℝ → E → ℝ}
    (hS : IsCompact S) (hU : UniqueDiffOn ℝ S) (hε₀ : 0 < ε₀)
    (hF : ContDiffOn ℝ n (F ε₀) S)
    (hCauchy : ∀ j ≤ n, ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ j (F ε) S x-iteratedFDerivWithin ℝ j (F ε₀) S x‖ ≤ C*ε₀^χ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ j ≤ n, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ j (F ε) S x‖ ≤ L := by
  obtain ⟨L0,hL0,hb⟩ := p53gConv_compact_jet_bound n hS hU hF
  let L := L0+max 0 C*ε₀^χ
  have hExtra : 0 ≤ max 0 C*ε₀^χ := mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hε₀.le χ)
  refine ⟨L,by dsimp [L]; linarith only [hL0,hExtra],?_⟩
  intro ε hε j hj x hx
  by_cases heq : ε=ε₀
  · subst ε
    exact (hb j hj x hx).trans (by dsimp [L]; linarith only [hExtra])
  have hsmall : ε < ε₀ := lt_of_le_of_ne hε.2 heq
  have hd := hCauchy j hj ε ⟨hε.1,hsmall⟩ x hx
  have ht := norm_le_norm_sub_add (iteratedFDerivWithin ℝ j (F ε) S x)
    (iteratedFDerivWithin ℝ j (F ε₀) S x)
  have hm := mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.rpow_nonneg hε₀.le χ)
  dsimp only [L]
  linarith only [hd,ht,hb j hj x hx,hm]

end CriticalCollapse.C3Fwd
