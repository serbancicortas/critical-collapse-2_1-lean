module

public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Elem

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
real-parameter chart component (source L.2561): the exponent of the
actual source power coordinate is exactly 1-c_epsilon squared. -/
theorem firstStripPower_exponent {c eps : ℝ} (ha : (cEps c eps)^2 < 1) :
    let m := 1/(2*(1-(cEps c eps)^2))
    1/(2*m) = 1-(cEps c eps)^2 := by
  dsimp only
  field_simp [(sub_pos.mpr ha).ne']

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
real-parameter chart component (source L.2561/L.2585): the reciprocal
Jacobian used by the source is the reciprocal of the exact derivative
of its power chart. The real similarity index is unrestricted by
integrality; the uncorrected source Jacobian is stated directly. -/
theorem firstStripPower_reciprocalJacobian {c eps v : ℝ}
    (ha : (cEps c eps)^2 < 1) :
    let m := 1/(2*(1-(cEps c eps)^2))
    2*m*|v|^((cEps c eps)^2) = ((1/(2*m))*|v|^(1/(2*m)-1))⁻¹ := by
  intro m
  rw [firstStripPower_exponent ha]
  have he : 1-(cEps c eps)^2-1 = -(cEps c eps)^2 := by ring
  rw [he, Real.rpow_neg (abs_nonneg v)]
  simp only [mul_inv_rev, inv_inv,m]
  field_simp [(sub_pos.mpr ha).ne']

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
physical-domain component (RR-64-B section 1.3): the entire literal
first strip stays on the negative outgoing half line. Its endpoint
is derived from the source curve, rather than assumed as chart data. -/
theorem firstStrip_negativeOutgoing {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hc : cEps c eps ≠ 0) :
    ∀ q ∈ {q : ℝ × ℝ | q ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
      q.2 ≤ vCurveEps c Λ eps (uEps eps)}, q.2 < 0 := by
  intro q hq
  exact hq.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hc (uEps_neg heps))

end CriticalCollapse.EpsChainB
