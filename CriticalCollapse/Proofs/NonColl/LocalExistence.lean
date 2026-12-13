module

public import CriticalCollapse.Proofs.NonColl.DataNeighbourhood

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191 Gcc258

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(source L.2383): the full BN-07 conclusion supplies the repaired corner;
landed GT-CONT-C then gives a relative neighbourhood of the entire cone
and centre. The logarithmic datum is proved smooth internally. Both
centre normalization and all three actual cone traces are retained.
The BN-07 hypothesis includes its C2 uniqueness clause verbatim. -/
theorem nonCollapsingDataDefinition_localNeighbourhood_of_inputs
    {c ε Λ uIn uEps X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    (hΛ : Λ < 0) (hu : uIn < uEps) (huEps : uEps < 0) (hX : uEps < X₂)
    (hXL : ContDiffOn ℝ 3 XL (Icc uEps X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc uEps X₂))
    (hRay : ∀ v ∈ Icc uEps X₂, GtCore148.edgeRay (Icc uEps X₂) XL v = 0)
    (hvertex : (XL uEps).1 = 0 ∧
      derivWithin (fun v => (XL v).1) (Icc uEps X₂) uEps = 1/2 ∧
      (XL uEps).2.1 = 0)
    (hrpos : ∀ v ∈ Ioc uEps X₂, 0 < (XL v).1)
    (hBN07 : ∃ δ > 0, ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (uEps-δ) uEps (uEps+δ)) Ω r φ ∧
      HasCenterData (Geom.kM (uEps-δ) uEps (uEps+δ)) (phiCenterLog ((1-ε)*c)) Ω r φ ∧
      (∀ v ∈ Icc uEps (uEps+δ), (r (uEps,v), Real.log (Ω (uEps,v)),
        φ (uEps,v)) = XL v) ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (Geom.kM (uEps-δ) uEps (uEps+δ)) Ω' r' φ' →
        HasCenterData (Geom.kM (uEps-δ) uEps (uEps+δ)) (phiCenterLog ((1-ε)*c)) Ω' r' φ' →
        (∀ v ∈ Icc uEps (uEps+δ), (r' (uEps,v), Real.log (Ω' (uEps,v)),
          φ' (uEps,v)) = XL v) →
        EqOn Ω' Ω (Geom.kM (uEps-δ) uEps (uEps+δ)) ∧
        EqOn r' r (Geom.kM (uEps-δ) uEps (uEps+δ)) ∧
        EqOn φ' φ (Geom.kM (uEps-δ) uEps (uEps+δ)))) :
    ∃ (N O : Set (ℝ × ℝ)), IsOpen O ∧ N = O ∩ Geom.kM uIn uEps X₂ ∧
      Geom.dataM uIn uEps X₂ ⊆ N ∧
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ N Ω r φ ∧
        HasCenterData N (phiCenterLog ((1-ε)*c)) Ω r φ ∧
        (∀ v ∈ Icc uEps X₂,
          (r (uEps,v),Real.log (Ω (uEps,v)),φ (uEps,v)) = XL v) := by
  have ha : ContDiffOn ℝ ⊤ (phiCenterLog ((1-ε)*c)) (Icc uIn uEps) := by
    unfold phiCenterLog
    apply contDiffOn_const.mul
    apply contDiffOn_id.neg.log
    intro t ht
    change -t ≠ 0
    linarith [ht.2]
  obtain ⟨δc,hδc,aN,haN,d,_,hopen,_,_⟩ :=
    nonCollapsingDataDefinition_localExistenceNearCorner_of_inputs
      hΛ hu hX ha hXL hrXL hRay hvertex hrpos hBN07
  obtain ⟨O,hO,hNO⟩ := hopen
  refine ⟨d.domain,O,hO,hNO,d.contains,d.lapse,d.radius,d.scalar,d.solution,?_,?_⟩
  · apply nonCollapsingDataDefinition_centerNormalization hu _ d
    intro t ht
    unfold phiCenterLog
    exact (differentiableAt_id.neg.log (by change -t ≠ 0; linarith [ht.2])).const_mul _
  · intro v hv
    have hd : (uEps,v) ∈ Geom.dataM uIn uEps X₂ := Or.inr ⟨rfl,hv⟩
    have hΩ : d.lapse (uEps,v) = Real.exp (XL v).2.1 := by
      simpa [mixedDatum] using d.data.1 hd
    have hr : d.radius (uEps,v) = (XL v).1 := by
      simpa [mixedDatum] using d.data.2.1 hd
    have hφ : d.scalar (uEps,v) = (XL v).2.2 := by
      simpa [mixedDatum] using d.data.2.2 hd
    rw [hΩ,Real.log_exp,hr,hφ]

end CriticalCollapse.NonColl
