module

public import CriticalCollapse.Proofs.C3Gauge.Normalized

@[expose] public section

namespace CriticalCollapse.C3Gauge

open Set CentreExt DoubleNull

/-- Graph node LOC4-GAUGE: restriction to a smaller domain
with unique derivatives preserves the regular centre. The Hawking mass uses
within-domain partials, so its restriction is justified explicitly. -/
lemma loc4Gauge_regularCentre_restrict {Λ : ℝ} {D Q : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hc : HasRegularCentreOn Λ D centerLine Ω r)
    (hsub : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) :
    HasRegularCentreOn Λ Q centerLine Ω r := by
  refine ⟨fun p hp => hc.1 p ⟨hsub hp.1,hp.2⟩,
    fun p hp => hc.2.1 p ⟨hsub hp.1,hp.2⟩, ?_⟩
  intro p hp
  have hd := hs.2.2.2.1.differentiableOn (by norm_num) p (hsub hp.1)
  have hu := Model2.partialU_subset hsub hQ hp.1 hd
  have hv := Model2.partialV_subset hsub hQ hp.1 hd
  unfold hawkingMass
  rw [hu,hv]
  exact hc.2.2 p ⟨hsub hp.1,hp.2⟩

/-- Graph node LOC4-GAUGE: every closed centre subtriangle
of a normalized C² solution lies in U_J, with its C² centre datum; no
smoothness or field equations in the new coordinates are added as premises. -/
theorem loc4Gauge_allRestrictions {Λ a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r)
    (hn : ∀ t ∈ Icc a b, partialV (centreTriangle a b) r (t,t) = 1/2)
    (hΩ : ∀ t ∈ Icc a b, Ω (t,t) = 1) :
    ∀ c δ : ℝ, 0 < δ → centreTriangle c (c+δ) ⊆ centreTriangle a b →
      ContDiffOn ℝ 2 (fun t => φ (t,t)) (Icc c (c+δ)) ∧
      (pullbackRhoT r,(fun q => Real.log (pullbackRhoT Ω q)),pullbackRhoT φ) ∈
        Loc4.classUJ Λ (fun t => φ (t,t)) c δ := by
  intro c δ hδ hsub
  have hQ : UniqueDiffOn ℝ (centreTriangle c (c+δ)) :=
    uniqueDiffOn_centreTriangle (by linarith)
  have hs' := Model2.isDoubleNullSolution_mono hs hsub hQ
  have hc' := loc4Gauge_regularCentre_restrict hs hc hsub hQ
  apply loc4Gauge_classUJ hΛ hδ hs' hc'
  · intro t ht
    have hp : (t,t) ∈ centreTriangle c (c+δ) := ⟨ht.1,le_rfl,ht.2⟩
    rw [Model2.partialV_subset hsub hQ hp
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hsub hp))]
    exact hn t ⟨(hsub hp).1,(hsub hp).2.2⟩
  · intro t ht
    have hp := hsub (show (t,t) ∈ centreTriangle c (c+δ) from ⟨ht.1,le_rfl,ht.2⟩)
    exact hΩ t ⟨hp.1,hp.2.2⟩

end CriticalCollapse.C3Gauge
