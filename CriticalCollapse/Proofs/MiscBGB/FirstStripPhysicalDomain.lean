module

public import CriticalCollapse.Proofs.RrChainD.FirstStripPhysicalScalarBulk
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set NCData Elem Riixi300 RrChainD Rrx294 O2Chain

/-- RR-O2 §2 and §4.3, physical first-strip domain for the printed
integrals. The closed strip has unique derivatives, is contained in
the closure of its interior, and contains every source characteristic
triangle through an admissible observation point. -/
theorem firstStrip_physical_integral_domain {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hce : cEps c ε ≠ 0) (hu : uIn < Elem.uEps ε) :
    let S := RrChainC.firstStrip c Λ uIn ε
    UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) ∧
      ∀ p ∈ S, characteristicRegion (cEps c ε) Λ p.1 p.2 ⊆ S := by
  intro S
  let ce := cEps c ε
  let t := Elem.uEps ε
  let v := epsilonSeam c Λ ε
  have ht : t < 0 := Elem.uEps_neg he
  obtain ⟨hS,hCurve,_⟩ := rr64b1_realIndexFirstStrip hΛ he hce (uIn := uIn)
  have hvEq : v = vCurve ce Λ t := hCurve t
  have hv : v < 0 := hvEq.symm ▸ xi_vCurve_neg_of_neg hce hΛ ht
  have hInv : uCurve ce Λ v = t := by
    rw [hvEq, Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hΛ ht]
  have hu' : uIn < uCurve ce Λ v := hInv.symm ▸ hu
  have hIn : (uIn,v) ∈ regionII ce Λ uIn :=
    ⟨le_rfl,hu.trans ht, (o2Mj_curveOrder (sq_pos_of_ne_zero hce) hΛ (hu.trans ht) hv).2 hu'.le,hv⟩
  obtain ⟨hDiff,hCl⟩ := regionIIBootXi_calculus hce hΛ hIn hu'
  refine ⟨by simpa only [S,hS] using hDiff,by simpa only [S,hS] using hCl,?_⟩
  intro p hp q hq
  have hp0 : p.2 < 0 := hp.2.trans_lt hv
  have hb0 := xi_uCurve_neg_of_neg hce hΛ hp0
  have hbt : uCurve ce Λ p.2 ≤ t := by
    rw [← hInv]
    apply (o2Mj_curveOrder (sq_pos_of_ne_zero hce) hΛ hb0 hv).1
    rw [Riid288.vCurve_uCurve (sq_pos_of_ne_zero hce) hΛ hp0]
    exact hp.2
  refine ⟨⟨hp.1.1.trans hq.1,hq.2.1.trans hbt,?_,hq.2.2.2.trans hp0.le⟩,
    hq.2.2.2.trans hp.2⟩
  rw [hCurve]
  exact hq.2.2.1

end CriticalCollapse.MiscBGB
