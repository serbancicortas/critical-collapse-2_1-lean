module

public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section

namespace CriticalCollapse.BondiConv2

open Set

/-- The action of the Bondi null vector `n = d_u - (1/2) gammabar d_r`,
arXiv v1 L.939–941. The scalar `gammabar` is its independent value at `q`.
Both partials use the frozen within-domain operators on the Bondi domain `B`. -/
noncomputable def bondiN (B : Set (ℝ × ℝ)) (gammabar : ℝ)
    (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialU B F q - (1 / 2) * gammabar * partialV B F q

/-- Graph node P:bondi-conversion-formulas, coordinate prerequisite
(arXiv v1 L.939–941): the named null derivative has the specified Bondi components. -/
theorem bondiN_definition (B : Set (ℝ × ℝ)) (gammabar : ℝ)
    (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    bondiN B gammabar F q =
      partialU B F q - (1 / 2) * gammabar * partialV B F q := rfl

/-- Graph node P:bondi-conversion-formulas, coordinate prerequisite
(arXiv v1 L.927–929): the pullback of gammabar is minus twice the frozen
double-null u derivative of the radius. Reuses the prior GT36 carrier. -/
theorem bondiGammabarConversion (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : Gt36.bondiGammabar D r p = -2 * partialU D r p := rfl

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.954): pointwise n conversion,
using only within-domain differentiability at the chart point. The value of
gammabar is supplied by the separately exposed coordinate relation L.868–870. -/
theorem bondiNConversion {D : Set (ℝ × ℝ)} {r F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : DifferentiableWithinAt ℝ r D p)
    (hF : DifferentiableWithinAt ℝ F (Gt36.bondiMap r '' D) (Gt36.bondiMap r p)) :
    bondiN (Gt36.bondiMap r '' D) (Gt36.bondiGammabar D r p)
        F (Gt36.bondiMap r p) =
      partialU D (fun q => F (Gt36.bondiMap r q)) p := by
  obtain ⟨hu, _⟩ := Gt36.gt36_chain_rule hD hp hr hF
  rw [bondiN_definition, hu, bondiGammabarConversion]
  ring

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.954), version consuming
an independently named Bondi gammabar field and its defining pullback relation.
This is exactly the coordinate input P:bondi-coordinates L.868–870. -/
theorem bondiNConversion_of_inputs {D : Set (ℝ × ℝ)} {r F gammabar : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : DifferentiableWithinAt ℝ r D p)
    (hF : DifferentiableWithinAt ℝ F (Gt36.bondiMap r '' D) (Gt36.bondiMap r p))
    (hgamma : gammabar (Gt36.bondiMap r p) = -2 * partialU D r p) :
    bondiN (Gt36.bondiMap r '' D) (gammabar (Gt36.bondiMap r p))
        F (Gt36.bondiMap r p) =
      partialU D (fun q => F (Gt36.bondiMap r q)) p := by
  rw [hgamma, ← bondiGammabarConversion D r p]
  exact bondiNConversion hD hp hr hF

end CriticalCollapse.BondiConv2
