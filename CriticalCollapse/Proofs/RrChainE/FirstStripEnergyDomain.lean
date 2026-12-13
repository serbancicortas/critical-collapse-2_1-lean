module

public import CriticalCollapse.Proofs.RrChainE.FirstStripMatchingGeometry
public import CriticalCollapse.Proofs.RiiEps.FirstStripCompact
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4).
Every evaluation point in the source first strip determines a matching
triangle inside the strip and the closure of its interior. If the
triangle meets the terminal incoming coordinate, its only point there
is the matching corner. -/
theorem rr64c1_energyDomain {n : ℕ} (hn : 4 ≤ n) {Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (he₁ : eps < 1) (hIn : uIn < sourceConeCutoff eps) :
    let c := Elem.b0c n
    let uEnd := sourceConeCutoff eps
    let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
    let D := firstStripSourceDomain n Λ uIn eps
    ∀ p ∈ D,
      let b := Function.invFunOn t (Icc uIn uEnd) p.2
      let T := (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q | t q.1 ≤ q.2}
      p.1 ≤ b ∧ b ≤ uEnd ∧ t b = p.2 ∧
      T ⊆ D ∧ T ⊆ closure (interior D) ∧
      (∀ q ∈ T, q.1 = uEnd → q = (uEnd,t uEnd)) := by
  intro c uEnd t D p hp b T
  have hn0 : 0 < n := by omega
  have hEnd : uEnd < 0 := Elem.uEps_neg he
  have hc : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr he₁).ne' (Elem.b0Par_c_pos n hn).ne'
  have hMono : MonotoneOn t (Icc uIn uEnd) := by
    intro x hx y hy hxy
    exact (rr64c1_matchingGeometry (n := n) (c := c) (eps := eps)
      hΛ hc hn0 hxy (hy.2.trans_lt hEnd)).2.2.1
  obtain ⟨htc,_,_,hs,_,_,hInv,_⟩ := rr64c1_matchingGeometry (n := n) (c := c)
    (eps := eps) hΛ hc hn0 hIn.le hEnd
  have hEval (q : ℝ × ℝ) :
      q ∈ D ↔ uIn ≤ q.1 ∧ q.1 ≤ uEnd ∧ t q.1 ≤ q.2 ∧ q.2 ≤ t uEnd := by
    simp only [D,c,firstStripSourceDomain,sourceStripEndpoint,t,uEnd,B0.b0Vchart,
      Eps290.vCurveEps_eq_vCurve,NCData.cEps,mem_ofPred_eq]
  obtain ⟨hpLo,hpHi,hpEdge,hpEnd⟩ := (hEval p).1 hp
  have hp₁ : p.1 ∈ Icc uIn uEnd := ⟨hpLo,hpHi⟩
  have hp₂ : p.2 ∈ Icc (t uIn) (t uEnd) :=
    ⟨(hMono (left_mem_Icc.mpr hIn.le) hp₁ hpLo).trans hpEdge,hpEnd⟩
  have hImage := htc.continuousOn.image_Icc_of_monotoneOn hIn.le hMono
  have hPre : p.2 ∈ t '' Icc uIn uEnd := by rwa [hImage]
  have hAt : t b = p.2 := Function.invFunOn_eq hPre
  have hbHi : b ≤ uEnd := (hs hp₂).2
  have hbLo : p.1 ≤ b := (hInv p.1 hp₁ p.2 hp₂).1 hpEdge
  have hSub : T ⊆ D := by
    intro q hq
    exact (hEval q).2 ⟨hpLo.trans hq.1.1.1,hq.1.1.2.trans hbHi,hq.2,
      hq.1.2.2.trans (hAt.le.trans hpEnd)⟩
  refine ⟨hbLo,hbHi,hAt,hSub,hSub.trans (first_strip_source_compact n hn hΛ he he₁ hIn).2,?_⟩
  intro q hq hqEnd
  obtain ⟨_,_,hqLo,hqHi⟩ := (hEval q).1 (hSub hq)
  rw [hqEnd] at hqLo
  exact Prod.ext hqEnd (le_antisymm hqHi hqLo)

end CriticalCollapse.RrChainE
