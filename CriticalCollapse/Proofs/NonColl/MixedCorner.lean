module

public import CriticalCollapse.Proofs.NonColl.CornerCollar

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191 Gcc258

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(source L.2383; GT-CONT source DM): reconstruct the actual mixed-corner
data from the complete BN-07 conclusion. The corner width is shrunk
inside the proof, preserving within-domain centre and cone traces.
This exposes the internally proved data for the common-chart
continuation argument; it does not assume MixedData separately. -/
theorem nonCollapsingDataDefinition_mixedCorner_of_inputs
    {Λ uIn uEps X₂ : ℝ} {a : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    (hu : uIn < uEps) (hX : uEps < X₂)
    (ha : ContDiffOn ℝ ⊤ a (Icc uIn uEps))
    (hXL : ContDiffOn ℝ 3 XL (Icc uEps X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc uEps X₂))
    (hRay : ∀ v ∈ Icc uEps X₂, GtCore148.edgeRay (Icc uEps X₂) XL v = 0)
    (hvertex : (XL uEps).1 = 0 ∧
      derivWithin (fun v => (XL v).1) (Icc uEps X₂) uEps = 1/2 ∧
      (XL uEps).2.1 = 0)
    (hrpos : ∀ v ∈ Ioc uEps X₂, 0 < (XL v).1)
    (hBN07 : ∃ δ > 0, ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (uEps-δ) uEps (uEps+δ)) Ω r φ ∧
      HasCenterData (Geom.kM (uEps-δ) uEps (uEps+δ)) a Ω r φ ∧
      (∀ v ∈ Icc uEps (uEps+δ), (r (uEps,v), Real.log (Ω (uEps,v)),
        φ (uEps,v)) = XL v) ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (Geom.kM (uEps-δ) uEps (uEps+δ)) Ω' r' φ' →
        HasCenterData (Geom.kM (uEps-δ) uEps (uEps+δ)) a Ω' r' φ' →
        (∀ v ∈ Icc uEps (uEps+δ), (r' (uEps,v), Real.log (Ω' (uEps,v)),
          φ' (uEps,v)) = XL v) →
        EqOn Ω' Ω (Geom.kM (uEps-δ) uEps (uEps+δ)) ∧
        EqOn r' r (Geom.kM (uEps-δ) uEps (uEps+δ)) ∧
        EqOn φ' φ (Geom.kM (uEps-δ) uEps (uEps+δ)))) :
    ∃ η : ℝ, ∃ Ω r φ : ℝ × ℝ → ℝ,
      MixedData 3 Λ uIn uEps X₂ η a XL Ω r φ := by
  obtain ⟨δ, hδ, Ω, r, φ, hs, hc, hcone, _hunique⟩ := hBN07
  let η := min δ (min (uEps-uIn) (X₂-uEps))
  have hη : 0 < η := lt_min hδ (lt_min (sub_pos.mpr hu) (sub_pos.mpr hX))
  have hηδ : η ≤ δ := min_le_left _ _
  have hηu : η ≤ uEps-uIn := (min_le_right _ _).trans (min_le_left _ _)
  have hηX : η ≤ X₂-uEps := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Geom.kM (uEps-η) uEps (uEps+η) ⊆
      Geom.kM (uEps-δ) uEps (uEps+δ) := by
    intro p hp
    exact ⟨by linarith [hp.1], hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩
  have hQ := gtContU_uniqueDiff_kM (show uEps-η < uEps by linarith)
    (show uEps < uEps+η by linarith)
  have hcη := nonCollapsingData_centerRestrict hs hc hsub hQ
  have hm : MixedData 3 Λ uIn uEps X₂ η a XL Ω r φ := by
    refine ⟨by norm_num, hu, hη, by linarith, by linarith,
      ha.of_le (by simp), hXL, hrXL, hRay, hvertex, hrpos,
      Model2.isDoubleNullSolution_mono hs hsub hQ, ?_, ?_, ?_⟩
    · intro p hp hpc
      have hp0 := hcη.1 p hp
      exact lt_of_le_of_ne hp0.1 (fun he => hpc (hp0.2.mp he.symm))
    · intro t ht
      have htQ : (t,t) ∈ Geom.kM (uEps-η) uEps (uEps+η) :=
        ⟨ht.1, ht.2, le_rfl, by linarith [ht.2]⟩
      have hct := hcη.2 (t,t) htQ rfl
      exact ⟨(hcη.1 (t,t) htQ).2.mpr rfl, hct.1, hct.2.2.2.2.1, hct.2.1⟩
    · intro v hv
      exact hcone v ⟨hv.1, by linarith [hv.2]⟩
  exact ⟨η,Ω,r,φ,hm⟩

end CriticalCollapse.NonColl
