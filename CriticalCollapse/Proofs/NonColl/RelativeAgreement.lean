module

public import CriticalCollapse.Proofs.NonColl.RelativeGeometry
public import CriticalCollapse.Proofs.NonColl.CentreNormalization

@[expose] public section

namespace CriticalCollapse.NonColl

open Set LocRi191 C3xK Gt36Q.Gluing

/-- Graph node P:non-collapsing-data-definition (L.2377, VP-8):
the maximal backward piece and the ENTIRE relatively open future piece
glue to one C3/C4 solution, retaining every future field value. The full
BN-09 geometry, its regular centres and its vertex jets are derived
internally. No finite-triangle restriction of the future is imposed. -/
theorem nonCollapsingDataDefinition_fullFutureAgreement
    {c ε Λ uIn uEps b : ℝ} {a : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ} {Ωc rc φc : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {ΩR rR φR : ℝ × ℝ → ℝ}
    (hu : uIn < uEps) (hb : uEps < b)
    (d : BackwardDevelopment 3 Λ (Geom.kM uIn uEps b)
      (Geom.dataM uIn uEps b) centerLine (phiCenterLog ((1-ε)*c)) Ωd rd φd)
    (hB : IsBackwardSolution c ε Λ uEps d.domain d.lapse d.radius d.scalar Ωc rc φc)
    (hF : IsDoubleNullSolution 3 Λ D ΩR rR φR)
    (hcF : HasCenterData D a ΩR rR φR)
    (hD : ∃ O, IsOpen O ∧ D = O ∩ CentreExt.centreTriangle uEps b)
    (hcone : ∀ v ∈ Icc uEps b, (uEps,v) ∈ D ∧
      ΩR (uEps,v) = Ωc v ∧ rR (uEps,v) = rc v ∧ φR (uEps,v) = φc v) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (d.domain ∪ D) Ω r φ ∧
      EqOn Ω d.lapse d.domain ∧ EqOn Ω ΩR D ∧
      EqOn r d.radius d.domain ∧ EqOn r rR D ∧
      EqOn φ d.scalar d.domain ∧ EqOn φ φR D := by
  obtain ⟨OL,hOL,hd⟩ := d.relativeOpen
  obtain ⟨OR,hOR,hDR⟩ := hD
  have hleft : Geom.kM uIn uEps b = centreLeftPiece uIn uEps b := by
    ext p
    change (uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ b) ↔
      (uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b) ∧ p.1 ≤ uEps
    tauto
  have hd' : d.domain = OL ∩ centreLeftPiece uIn uEps b :=
    hd.trans (congrArg (fun S => OL ∩ S) hleft)
  have hconeO : ∀ v ∈ Icc uEps b, (uEps,v) ∈ OL ∩ OR := by
    intro v hv
    have hL := d.contains (Or.inr (show (uEps,v) ∈
      {p : ℝ × ℝ | p.1 = uEps ∧ p.2 ∈ Icc uEps b} from ⟨rfl,hv⟩))
    exact ⟨(hd' ▸ hL).1,(hDR ▸ (hcone v hv).1).1⟩
  obtain ⟨G⟩ := nonCollapsingData_relativeGluingGeometry hu hb hOL hOR hconeO
  rw [← hd',← hDR] at G
  exact nonCollapsingDataDefinition_agreementSolution G hB hF hcF
    (fun v hv => d.contains (Or.inr ⟨rfl,hv⟩))
    (fun v hv => (hcone v hv).2)

end CriticalCollapse.NonColl
