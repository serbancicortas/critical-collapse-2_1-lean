module

public import CriticalCollapse.Proofs.BnChainD.Inverse

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-07, quantitative distance from the moving edge
: the radial margin mu and upper slope
C place every inverse image of [0,r_in+mu/2] at least mu/(2C)
inside the ingoing-coordinate edge. -/
theorem bnc07_inverse_margin {a X rIn μ C ρ x : ℝ}
    (hC : 0 < C) {r r' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a X, HasDerivWithinAt r (r' t) (Icc a X) t)
    (hbound : ∀ t ∈ Icc a X, |r' t| ≤ C)
    (hx : x ∈ Icc a X) (hρ : ρ ≤ rIn+μ/2)
    (hinverse : r x=ρ) (hmargin : rIn+μ ≤ r X) :
    x ≤ X-μ/(2*C) := by
  have he := (convex_Icc a X).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht)
    hx (show X ∈ Icc a X from ⟨hx.1.trans hx.2,le_rfl⟩)
  simp only [Real.norm_eq_abs,hinverse,abs_of_nonneg (sub_nonneg.mpr hx.2)] at he
  have hlo : μ/2 ≤ r X-ρ := by linarith
  have hdiff : μ/2 ≤ C*(X-x) := hlo.trans ((le_abs_self _).trans he)
  have hdiv : μ/(2*C) ≤ X-x := by
    apply (div_le_iff₀ (show 0 < 2*C by positivity)).mpr
    nlinarith
  linarith

/-- Graph node BNC-07, the fixed compact segment
: continuity of X^sharp and the
uniform radial margin place every moving inverse in the same
fixed segment for all sufficiently large indices. -/
theorem bnc07_eventual_common_segment {a X₀ rIn μ C : ℝ}
    (hμ : 0 < μ) (hC : 0 < C)
    {X : ℕ → ℝ} {r r' ξ : ℕ → ℝ → ℝ}
    (hX : Tendsto X atTop (𝓝 X₀))
    (hd : ∀ n, ∀ t ∈ Icc a (X n), HasDerivWithinAt (r n) (r' n t) (Icc a (X n)) t)
    (hbound : ∀ n, ∀ t ∈ Icc a (X n), |r' n t| ≤ C)
    (hmap : ∀ n, MapsTo (ξ n) (Icc 0 (rIn+μ/2)) (Icc a (X n)))
    (hinverse : ∀ n, ∀ ρ ∈ Icc 0 (rIn+μ/2), r n (ξ n ρ)=ρ)
    (hmargin : ∀ n, rIn+μ ≤ r n (X n)) :
    ∀ᶠ n in atTop, MapsTo (ξ n) (Icc 0 (rIn+μ/2)) (Icc a (X₀-μ/(4*C))) := by
  have hp : X₀ < X₀+μ/(4*C) := by
    have hpos : 0 < μ/(4*C) := by positivity
    linarith
  filter_upwards [hX.eventually (eventually_lt_nhds hp)] with n hn ρ hρ
  have hb := bnc07_inverse_margin hC (hd n) (hbound n) (hmap n hρ) hρ.2
    (hinverse n ρ hρ) (hmargin n)
  refine ⟨(hmap n hρ).1,?_⟩
  have heq : μ/(2*C) = 2*(μ/(4*C)) := by field_simp; ring
  rw [heq] at hb
  linarith

end CriticalCollapse.BnChainD
