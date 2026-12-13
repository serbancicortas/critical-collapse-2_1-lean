module

public import CriticalCollapse.Proofs.RiiAux.BoundaryExtension

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set Filter Topology RiiAux

/-- Graph nodes RII-C0B and RII-C0X (RII-MAIN-GAPS §5.2 and §5.5):
a uniform vertical derivative bound gives precisely the Cauchy premise of the
landed RII-LEXT export. This local analytic helper allows one-sided derivatives
on the lower and lateral edges of the rectangle. -/
theorem verticalCauchy_of_derivative_bound {a b V₁ L : ℝ} {F dF : ℝ × ℝ → ℝ}
    (hL : 0 ≤ L)
    (hd : ∀ u ∈ Icc a b, ∀ V ∈ Ico V₁ 0,
      HasDerivWithinAt (fun W => F (u, W)) (dF (u, V)) (Ico V₁ 0) V)
    (hbound : ∀ p ∈ openRectangle a b V₁, |dF p| ≤ L) :
    UniformVerticalCauchy F a b V₁ := by
  intro ε hε
  refine ⟨ε / (2 * (L + 1)), by positivity, ?_⟩
  intro u hu v hv w hw hvδ hwδ
  have hLip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun V hV => hd u hu V hV)
    (fun V hV => by simpa only [Real.norm_eq_abs] using hbound (u, V) ⟨hu, hV⟩)
    (convex_Ico V₁ 0) hw hv
  have hdist : |v - w| < ε / (2 * (L + 1)) := by
    rw [abs_lt]
    constructor <;> linarith [hv.2, hw.2]
  have hsmall : L * (ε / (2 * (L + 1))) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (L + 1))]
    nlinarith
  rw [Real.dist_eq]
  have hLip' : |F (u, v) - F (u, w)| ≤ L * |v - w| := by
    simpa only [Real.norm_eq_abs] using hLip
  exact hLip'.trans_lt
    ((mul_le_mul_of_nonneg_left hdist.le hL).trans_lt hsmall)

/-- Graph nodes RII-C0B and RII-C0X (RII-MAIN-GAPS §5.1–5.5):
construct the continuous C0-minus extension from a local bounded vertical
derivative, by applying the landed RII-LEXT theorem. -/
theorem localExtension_of_derivative_bound {a b V₁ L : ℝ} (hV : V₁ < 0)
    {F dF : ℝ × ℝ → ℝ} (hF : ContinuousOn F (openRectangle a b V₁))
    (hL : 0 ≤ L)
    (hd : ∀ u ∈ Icc a b, ∀ V ∈ Ico V₁ 0,
      HasDerivWithinAt (fun W => F (u, W)) (dF (u, V)) (Ico V₁ 0) V)
    (hbound : ∀ p ∈ openRectangle a b V₁, |dF p| ≤ L) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (closedRectangle a b V₁) ∧
      EqOn G F (openRectangle a b V₁) := by
  exact riiLext hV hF (verticalCauchy_of_derivative_bound hL hd hbound)

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): extending log gamma gives
a positive continuous extension of gamma. Positivity survives at the boundary
without any uniform lower bound at the excluded vertex. -/
theorem positiveExtension_of_log {S P : Set (ℝ × ℝ)} {γ L : ℝ × ℝ → ℝ}
    (hL : ContinuousOn L P) (heq : EqOn L (fun p => Real.log (γ p)) S)
    (hγ : ∀ p ∈ S, 0 < γ p) :
    ContinuousOn (fun p => Real.exp (L p)) P ∧
      EqOn (fun p => Real.exp (L p)) γ S ∧
      ∀ p ∈ P, 0 < Real.exp (L p) := by
  refine ⟨hL.rexp, ?_, fun p _ => Real.exp_pos _⟩
  intro p hp
  change Real.exp (L p) = γ p
  rw [heq hp, Real.exp_log (hγ p hp)]

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5, final paragraph):
the extended gamma and outgoing radius derivative give continuous extensions
of Omega-bar squared, Omega-bar, and the mixed radius derivative by the
literal product identities. These are extension values, not newly asserted
within-domain derivatives of an unproved extended solution. -/
theorem c0x_product_extensions {S P : Set (ℝ × ℝ)} {Λ : ℝ}
    {γ h r Ω2 k γ₀ h₀ r₀ : ℝ × ℝ → ℝ}
    (hγ : ContinuousOn γ₀ P) (hh : ContinuousOn h₀ P) (hr : ContinuousOn r₀ P)
    (eγ : EqOn γ₀ γ S) (eh : EqOn h₀ h S) (er : EqOn r₀ r S)
    (hΩ : ∀ p ∈ S, Ω2 p = γ p * h p)
    (hk : ∀ p ∈ S, k p = (Λ / 2) * Ω2 p * r p)
    (hγpos : ∀ p ∈ P, 0 < γ₀ p) (hhpos : ∀ p ∈ P, 0 < h₀ p) :
    ContinuousOn (fun p => γ₀ p * h₀ p) P ∧
      EqOn (fun p => γ₀ p * h₀ p) Ω2 S ∧
      (∀ p ∈ P, 0 < γ₀ p * h₀ p) ∧
      ContinuousOn (fun p => Real.sqrt (γ₀ p * h₀ p)) P ∧
      EqOn (fun p => Real.sqrt (γ₀ p * h₀ p)) (fun p => Real.sqrt (Ω2 p)) S ∧
      ContinuousOn (fun p => (Λ / 2) * (γ₀ p * h₀ p) * r₀ p) P ∧
      EqOn (fun p => (Λ / 2) * (γ₀ p * h₀ p) * r₀ p) k S := by
  have eΩ : EqOn (fun p => γ₀ p * h₀ p) Ω2 S := by
    intro p hp
    change γ₀ p * h₀ p = Ω2 p
    rw [eγ hp, eh hp, hΩ p hp]
  exact ⟨hγ.mul hh, eΩ, fun p hp => mul_pos (hγpos p hp) (hhpos p hp),
    (hγ.mul hh).sqrt, fun p hp => congrArg Real.sqrt (eΩ hp),
    ((hγ.mul hh).const_mul (Λ / 2)).mul hr,
    fun p hp => by
      change (Λ / 2) * (γ₀ p * h₀ p) * r₀ p = k p
      rw [show γ₀ p * h₀ p = Ω2 p from eΩ hp, er hp, hk p hp]⟩

end CriticalCollapse.RiiOwnerB
