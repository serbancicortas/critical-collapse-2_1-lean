module

public import CriticalCollapse.Proofs.NonColl.SourceNeighbourhood
public import CriticalCollapse.Proofs.NonColl.DefinitionAssembly

@[expose] public section
namespace CriticalCollapse.NonColl
open Set Filter CentreExt Loc4 Loc4b LocRi191 Gcc258
open scoped Topology ContDiff

/-- Graph node P:non-collapsing-data-definition (arXiv v1 L.2427--2383,
VP-8): the source characteristic data construct a maximal backward
solution and glue to every entire future development with those same
data. The corner, ordinary relative neighbourhood and maximal union
are constructed from landed results. No BN-07, local-existence,
compatibility, collar or maximal-development premise is imposed.
The complete source cone may extend beyond the interior vertex chart;
only its Definition 6.1 prescription near the vertex is used there. -/
theorem nonCollapsingDataDefinition_sourceData
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ)
    (hw : ContDiffOn ℝ 3 w (Icc t b))
    (hwp : ∀ v ∈ Icc t b, 0 < w v) (hw0 : w t = 1)
    (hODE : ∀ v ∈ Icc t b,
      HasDerivWithinAt (fun s => Real.log ((w s)^2))
        ((derivWithin (derivWithin (fun s => r (t,s)) (Icc t b)) (Icc t b) v +
          r (t,v)*((1-ε)*derivWithin (fun s => φ (t,s)) (Icc t b) v)^2) /
            derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v)
    {X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ} (hbX : b ≤ X₂)
    (hXL : ContDiffOn ℝ 3 XL (Icc t X₂))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X₂))
    (hRay : ∀ v ∈ Icc t X₂, GtCore148.edgeRay (Icc t X₂) XL v = 0)
    (hrpos : ∀ v ∈ Ioc t X₂, 0 < (XL v).1)
    (hInterior : ∀ v ∈ Icc t b, XL v =
      (r (t,v),Real.log ((w v)^2),(1-ε)*φ (t,v))) :
    ∃ m : BackwardDevelopment 3 Λ (Geom.kM a t X₂)
      (Geom.dataM a t X₂) centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment m ∧
      m.domain = backwardUnionDomain 3 Λ (Geom.kM a t X₂)
        (Geom.dataM a t X₂) centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.2) ∧
      IsDoubleNullSolution 3 Λ m.domain m.lapse m.radius m.scalar ∧
      HasCenterData m.domain (phiCenterLog ((1-ε)*c)) m.lapse m.radius m.scalar ∧
      (∀ u ∈ Icc a t, m.scalar (u,u) = -((1-ε)*c) * Real.log (-u)) ∧
      (∀ v ∈ Icc t X₂,
        m.lapse (t,v) = Real.exp (XL v).2.1 ∧
        m.radius (t,v) = (XL v).1 ∧ m.scalar (t,v) = (XL v).2.2) ∧
      (∀ (D : Set (ℝ × ℝ)) (ΩF rF φF : ℝ × ℝ → ℝ) (aF : ℝ → ℝ),
        IsDoubleNullSolution 3 Λ D ΩF rF φF →
        HasCenterData D aF ΩF rF φF →
        (∃ O, IsOpen O ∧ D = O ∩ CentreExt.centreTriangle t X₂) →
        (∀ v ∈ Icc t X₂, (t,v) ∈ D ∧
          ΩF (t,v) = Real.exp (XL v).2.1 ∧
          rF (t,v) = (XL v).1 ∧ φF (t,v) = (XL v).2.2) →
        ∃ Ω r φ : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ (m.domain ∪ D) Ω r φ ∧
          EqOn Ω m.lapse m.domain ∧ EqOn Ω ΩF D ∧
          EqOn r m.radius m.domain ∧ EqOn r rF D ∧
          EqOn φ m.scalar m.domain ∧ EqOn φ φF D) := by
  have hlocal := nonCollapsingDataDefinition_sourceNeighbourhood
    hat htb hb hΛ hc hε hε2 hs hcs hw hwp hw0 hODE
    hbX hXL hrXL hRay hrpos hInterior
  obtain ⟨vertex,_⟩ := nonCollapsingDataDefinition_sourceConeCorner
    hat htb hb hΛ hc hε hε2 hs hcs hw hwp hw0 hODE
    hbX hrXL hInterior
  obtain ⟨m,hm,hunion,hB⟩ := nonCollapsingDataDefinition_of_localNeighbourhood
    hΛ hat (htb.trans hb) (htb.trans_le hbX) hXL hrXL hRay vertex hrpos hlocal
  refine ⟨m,hm,hunion,hB.1,hB.2.1,?_,?_,?_⟩
  · intro u hu
    have hp : (u,u) ∈ m.domain := m.contains (Or.inl ⟨rfl,hu⟩)
    exact (hB.2.1.2 (u,u) hp rfl).2.1
  · intro v hv
    exact hB.2.2 v (m.contains (Or.inr ⟨rfl,hv⟩))
  · intro D ΩF rF φF aF hF hcF hD hcone
    exact nonCollapsingDataDefinition_fullFutureAgreement hat (htb.trans_le hbX) m hB hF hcF hD hcone

end CriticalCollapse.NonColl
