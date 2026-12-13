module

public import CriticalCollapse.Proofs.NonColl.LocalSource
public import CriticalCollapse.Proofs.NonColl.Neighbourhood

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191 Gcc258

/-- Graph node P:non-collapsing-data-definition (L.2368–2383, VP-8):
the complete BN-07 conclusion supplies the prescribed-data neighbourhood,
which gives the maximal backward solution. This path uses the audited
ordinary-neighbourhood replacement; no relative openness, collar, or
separate local-existence conclusion is assumed. -/
theorem nonCollapsingDataDefinition_backward_of_inputs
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
    ∃ m : BackwardDevelopment 3 Λ (Geom.kM uIn uEps X₂)
      (Geom.dataM uIn uEps X₂) centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment m ∧
      m.domain = backwardUnionDomain 3 Λ (Geom.kM uIn uEps X₂)
        (Geom.dataM uIn uEps X₂) centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum uEps (phiCenterLog ((1-ε)*c)) XL p).2.2) ∧
      IsBackwardSolution c ε Λ uEps m.domain m.lapse m.radius m.scalar
        (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1) (fun v => (XL v).2.2) := by
  have hlocal := nonCollapsingDataDefinition_localExistence_of_inputs
    hΛ hu huEps hX hXL hrXL hRay hvertex hrpos hBN07
  exact nonCollapsingDataDefinition_of_localNeighbourhood
    hΛ hu huEps hX hXL hrXL hRay hvertex hrpos hlocal

end CriticalCollapse.NonColl
