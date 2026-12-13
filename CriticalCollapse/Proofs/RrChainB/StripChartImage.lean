module

public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerWeights

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem GammaCe Rrx294 RrChainC

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3): every
point of the ACTUAL first strip belongs to one of the closed outgoing
chart intervals in the source seam theorem. This derives the chart-image
coverage from the actual strip and real power coordinate definitions;
no source/image membership hypothesis is assumed. -/
theorem rrF1ChDef_actualStripImage {n : ℕ} {L c eps uIn : ℝ}
    (hn : 4 ≤ n) (hL : L < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (he : 0 < eps) (he16 : eps ≤ 1/16) :
    let m := firstStripIndex c eps
    let P := fun v : ℝ => -|v|^(1/(2*m))
    ∀ p ∈ firstStrip c L uIn eps,
      p.2 < 0 ∧ ∃ A < P (uEps eps),
        P p.2 ∈ Icc A (P (epsilonSeam c L eps)) := by
  intro m P p hp
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hpar := rrP_parameterShifts hc0 hc1 he.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hpar.2.2.2.1])
  have ht : (cEps c eps)^2 < 1 := hpar.2.2.2.2.1.trans_lt hc1
  have hm : 0 < m := by dsimp [m,firstStripIndex]; positivity
  have hb : epsilonSeam c L eps < 0 :=
    vCurveEps_neg c L eps _ hL hce (uEps_neg he)
  have hv : p.2 < 0 := hp.2.trans_lt hb
  have hP : P p.2 ≤ P (epsilonSeam c L eps) := by
    change -|p.2|^(1/(2*m)) ≤ -|epsilonSeam c L eps|^(1/(2*m))
    apply neg_le_neg
    apply Real.rpow_le_rpow (abs_nonneg _)
    · rw [abs_of_neg hv,abs_of_neg hb]
      exact neg_le_neg hp.2
    · positivity
  let A := min (P p.2) (P (uEps eps))-1
  have hA : A < P (uEps eps) := by dsimp [A]; linarith only [min_le_right (P p.2) (P (uEps eps))]
  refine ⟨hv,A,hA,?_,hP⟩
  dsimp only [A]
  linarith only [min_le_left (P p.2) (P (uEps eps))]

end CriticalCollapse.RrChainB
