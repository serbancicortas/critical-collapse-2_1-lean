module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyDomain
public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Geom RiiEps

/-- Graph node RR-64-C1 (RR-O2 §4.0; RR-63D-64C1 §2.4).
The closed energy triangle is the relative past of its vertex in the
physical first strip. Its two integration edges and matching edge therefore
lie in every relative bootstrap past containing the vertex. -/
theorem rr64c1_triangleEqRelativePast {n : ℕ} (hn : 4 ≤ n) {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (he₁ : eps < 1) (hIn : uIn < sourceConeCutoff eps) :
    let c := Elem.b0c n
    let uEnd := sourceConeCutoff eps
    let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
    let D := firstStripSourceDomain n Λ uIn eps
    ∀ p ∈ D,
      let b := Function.invFunOn t (Icc uIn uEnd) p.2
      let T := (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q | t q.1 ≤ q.2}
      T = D ∩ bCone p := by
  intro c uEnd t D p hp b T
  obtain ⟨_,_,hAt,hSub,_,_⟩ := rr64c1_energyDomain hn hΛ he he₁ hIn p hp
  change t b = p.2 at hAt
  have hn₀ : 0 < n := by omega
  have hEnd : uEnd < 0 := Elem.uEps_neg he
  have hc : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr he₁).ne' (Elem.b0Par_c_pos n hn).ne'
  have hEval (q : ℝ × ℝ) : q ∈ D ↔
      q.1 ∈ Icc uIn uEnd ∧ t q.1 ≤ q.2 ∧ q.2 ≤ t uEnd := by
    simp only [D,c,firstStripSourceDomain,sourceStripEndpoint,t,uEnd,B0.b0Vchart,
      Eps290.vCurveEps_eq_vCurve,NCData.cEps,mem_ofPred_eq,mem_Icc,and_assoc]
  have hMono : MonotoneOn t (Icc uIn uEnd) := by
    intro x _ y hy hxy
    exact (rr64c1_matchingGeometry (n := n) hΛ hc hn₀ hxy (hy.2.trans_lt hEnd)).2.2.1
  obtain ⟨_,_,_,_,_,_,hOrder,_⟩ := rr64c1_matchingGeometry (n := n) hΛ hc hn₀ hIn.le hEnd
  obtain ⟨hp₁,hpLow,hpHigh⟩ := (hEval p).1 hp
  have hp₂ : p.2 ∈ Icc (t uIn) (t uEnd) :=
    ⟨(hMono (left_mem_Icc.mpr hIn.le) hp₁ hp₁.1).trans hpLow,hpHigh⟩
  ext q
  constructor
  · intro hq
    exact ⟨hSub hq, hq.1.1.1, hq.1.2.2.trans_eq hAt⟩
  · rintro ⟨hq,hPast⟩
    obtain ⟨hq₁,hqLow,_⟩ := (hEval q).1 hq
    have hqHi : q.1 ≤ b := (hOrder q.1 hq₁ p.2 hp₂).1 (hqLow.trans hPast.2)
    exact ⟨⟨⟨hPast.1,hqHi⟩,⟨(hMono hp₁ hq₁ hPast.1).trans hqLow,
      hPast.2.trans_eq hAt.symm⟩⟩,hqLow⟩

end CriticalCollapse.RrChainE
