module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-07, inverse C⁰ estimate: lower radial slope c gives the inverse error bound delta/c
from the radius error delta. Both inverse images lie in the same
closed segment, and the two radial evaluations have equal area radius. -/
theorem bnc07_inverse_error {a b c δ ρ : ℝ} (hc : 0 < c)
    {r r' s : ℝ → ℝ} {x y : ℝ}
    (hr : ContinuousOn r (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt r (r' t) (Icc a b) t)
    (hlow : ∀ t ∈ Icc a b, c ≤ r' t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hrx : r x = ρ) (hsy : s y = ρ) (he : |r y-s y| ≤ δ) :
    |x-y| ≤ δ/c := by
  have hcont : ContinuousOn (fun t => r t-c*t) (Icc a b) :=
    hr.sub (continuous_const.mul continuous_id).continuousOn
  have hmono : MonotoneOn (fun t => r t-c*t) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
    · intro t ht
      exact ((hd t (interior_subset ht)).sub
        ((hasDerivWithinAt_id t (Icc a b)).const_mul c)).mono interior_subset
    · intro t ht
      linarith [hlow t (interior_subset ht)]
  have hbound : c*|x-y| ≤ |r x-r y| := by
    rcases le_total x y with hxy | hyx
    · have hh := hmono hx hy hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      have hh' : c*(y-x) ≤ r y-r x := by dsimp at hh; linarith
      have hnn : 0 ≤ r y-r x := (mul_nonneg hc.le (sub_nonneg.mpr hxy)).trans hh'
      rw [abs_sub_comm,abs_of_nonneg hnn]
      linarith
    · have hh := hmono hy hx hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hh' : c*(x-y) ≤ r x-r y := by dsimp at hh; linarith
      exact hh'.trans (le_abs_self _)
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm]
  apply hbound.trans
  rw [hrx,← hsy,abs_sub_comm]
  exact he

/-- Graph node BNC-07, inverse convergence: uniform convergence of the radial functions and a fixed
positive lower slope yield uniform convergence of their inverses,
including both endpoints of the common area-radius interval. -/
theorem bnc07_inverse_uniform {a b c : ℝ} (hc : 0 < c) {I : Set ℝ}
    {r r' : ℝ → ℝ} {rn ξn : ℕ → ℝ → ℝ} {ξ : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt r (r' t) (Icc a b) t)
    (hlow : ∀ t ∈ Icc a b, c ≤ r' t)
    (hm : MapsTo ξ I (Icc a b)) (hmn : ∀ n, MapsTo (ξn n) I (Icc a b))
    (hξ : ∀ ρ ∈ I, r (ξ ρ) = ρ) (hξn : ∀ n, ∀ ρ ∈ I, rn n (ξn n ρ) = ρ)
    (he : TendstoUniformlyOn rn r atTop (Icc a b)) :
    TendstoUniformlyOn ξn ξ atTop I := by
  rw [Metric.tendstoUniformlyOn_iff] at he ⊢
  intro ε hε
  filter_upwards [he (c*ε/2) (by positivity)] with n hn ρ hρ
  have hb := bnc07_inverse_error hc hr hd hlow (hm hρ) (hmn n hρ)
    (hξ ρ hρ) (hξn n ρ hρ) (by
      simpa only [Real.dist_eq] using (hn (ξn n ρ) (hmn n hρ)).le)
  rw [Real.dist_eq]
  have heq : c*ε/2/c = ε/2 := by field_simp
  rw [heq] at hb
  linarith

/-- Graph node BNC-07, moving-composition step
: uniform convergence of functions and
of their arguments gives uniform convergence of the compositions,
using only uniform continuity of the fixed limit on the compact
source segment. -/
theorem bnc07_composition_uniform {A X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {I : Set A} {S : Set X} {fn : ℕ → X → Y} {f : X → Y}
    {ξn : ℕ → A → X} {ξ : A → X}
    (hf : UniformContinuousOn f S)
    (hfn : TendstoUniformlyOn fn f atTop S)
    (hξn : TendstoUniformlyOn ξn ξ atTop I)
    (hm : MapsTo ξ I S) (hmn : ∀ n, MapsTo (ξn n) I S) :
    TendstoUniformlyOn (fun n x => fn n (ξn n x)) (fun x => f (ξ x)) atTop I := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hf (ε/2) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hfn (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hξn δ hδ] with n hn hξ x hx
  have h₁ := hd (ξ x) (hm hx) (ξn n x) (hmn n hx) (hξ x hx)
  have h₂ := hn (ξn n x) (hmn n hx)
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- Graph node BNC-07, compact data segment: the positive margin puts the complete closed data
segment inside K₀⁻, even at its centre endpoint. -/
theorem bnc07_compact_segment {uIn u₀ X μ C : ℝ}
    (hu : uIn < u₀) (hμ : 0 < μ) (hC : 0 < C) :
    IsCompact ({uIn} ×ˢ Icc uIn (X-μ/(4*C))) ∧
      ({uIn} ×ˢ Icc uIn (X-μ/(4*C))) ⊆
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < u₀ ∧ p.1 ≤ p.2 ∧ p.2 < X} := by
  refine ⟨isCompact_singleton.prod isCompact_Icc,?_⟩
  rintro ⟨u,v⟩ ⟨hu',hv⟩
  have he : u=uIn := mem_singleton_iff.mp hu'
  subst u
  have hp : 0 < μ/(4*C) := by positivity
  exact ⟨le_rfl,hu,hv.1,lt_of_le_of_lt hv.2 (by linarith)⟩

end CriticalCollapse.BnChainD
