module

public import CriticalCollapse.Proofs.NonColl.SourceConstruction
public import CriticalCollapse.Proofs.NonColl.RelativeAgreement

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191 Gcc258

/-- Graph node P:non-collapsing-data-definition (L.2368–2383, VP-8):
complete assembly in the prescribed mixed chart. The full BN-07 input
gives the local neighbourhood and maximal backward union internally.
All centre/cone clauses are stated directly. The resulting fields glue
to EVERY entire relatively open future development with the same cone
data, retaining every future field value. The graph's separate geometric
bridge is not asserted. Actual Def.6.1 datum identification and BN-07
instantiation remain the named conditional obligations. -/
theorem nonCollapsingDataDefinition_of_inputs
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
      IsDoubleNullSolution 3 Λ m.domain m.lapse m.radius m.scalar ∧
      HasCenterData m.domain (phiCenterLog ((1-ε)*c)) m.lapse m.radius m.scalar ∧
      (∀ u ∈ Icc uIn uEps, m.scalar (u,u) = -((1-ε)*c) * Real.log (-u)) ∧
      (∀ v ∈ Icc uEps X₂,
        m.lapse (uEps,v) = Real.exp (XL v).2.1 ∧
        m.radius (uEps,v) = (XL v).1 ∧ m.scalar (uEps,v) = (XL v).2.2) ∧
      (∀ (D : Set (ℝ × ℝ)) (ΩF rF φF : ℝ × ℝ → ℝ) (aF : ℝ → ℝ),
        IsDoubleNullSolution 3 Λ D ΩF rF φF →
        HasCenterData D aF ΩF rF φF →
        (∃ O, IsOpen O ∧ D = O ∩ CentreExt.centreTriangle uEps X₂) →
        (∀ v ∈ Icc uEps X₂, (uEps,v) ∈ D ∧
          ΩF (uEps,v) = Real.exp (XL v).2.1 ∧
          rF (uEps,v) = (XL v).1 ∧ φF (uEps,v) = (XL v).2.2) →
        ∃ Ω r φ : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ (m.domain ∪ D) Ω r φ ∧
          EqOn Ω m.lapse m.domain ∧ EqOn Ω ΩF D ∧
          EqOn r m.radius m.domain ∧ EqOn r rF D ∧
          EqOn φ m.scalar m.domain ∧ EqOn φ φF D) := by
  obtain ⟨m,hm,hunion,hB⟩ := nonCollapsingDataDefinition_backward_of_inputs
    hΛ hu huEps hX hXL hrXL hRay hvertex hrpos hBN07
  refine ⟨m,hm,hunion,hB.1,hB.2.1,?_,?_,?_⟩
  · intro u hu
    have hp : (u,u) ∈ m.domain := m.contains (Or.inl ⟨rfl,hu⟩)
    exact (hB.2.1.2 (u,u) hp rfl).2.1
  · intro v hv
    exact hB.2.2 v (m.contains (Or.inr ⟨rfl,hv⟩))
  · intro D ΩF rF φF aF hF hcF hD hcone
    exact nonCollapsingDataDefinition_fullFutureAgreement hu hX m hB hF hcF hD hcone

end CriticalCollapse.NonColl
