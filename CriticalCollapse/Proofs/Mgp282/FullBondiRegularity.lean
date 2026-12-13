module

public import CriticalCollapse.Proofs.Mgp282.H1Centre

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180

/-- Graph node MG-H1#hardy-ibp (MASS-GAP L388–398): the full,
centre-inclusive Bondi gamma-bar and gamma fields are differentiable and
the gamma-bar radial derivative is continuous. Only the source C²
geometry and the landed Bondi chart are used. -/
lemma fullBondi_geometric_regularity {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p) :
    DifferentiableOn ℝ (bondiGamBar D r a) (bondiImage D r a) ∧
    DifferentiableOn ℝ (bondiGam D Ω2 r a) (bondiImage D r a) ∧
    ContinuousOn (partialV (bondiImage D r a) (bondiGamBar D r a)) (bondiImage D r a) := by
  obtain ⟨_, _, _, hInv, _, _, _⟩ := bondi_ctx hΛ h ha hDp hv
  let inv := Function.invFunOn (chartMap (uB D r) r) (deltaP a)
  have hmap : MapsTo inv (bondiImage D r a) (deltaP a) :=
    (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn
  have hgb : DifferentiableOn ℝ (bondiGamBar D r a) (bondiImage D r a) := by
    intro q hq
    exact ((MassGap194.geom_dn hΛ h ha hDp hv (hmap hq)).1).comp q (hInv q hq) hmap
  have hgam : DifferentiableOn ℝ (bondiGam D Ω2 r a) (bondiImage D r a) := by
    intro q hq
    exact ((MassGap194.geom_dn hΛ h ha hDp hv (hmap hq)).2.1).comp q (hInv q hq) hmap
  refine ⟨hgb, hgam, ?_⟩
  exact ((continuousOn_const.mul continuous_snd.continuousOn).mul hgam.continuousOn).congr
    (fun q hq => clause_B3 hΛ h ha hDp hv q hq)

end CriticalCollapse.Mgp282
