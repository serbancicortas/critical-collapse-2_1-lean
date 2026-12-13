module

public import CriticalCollapse.Proofs.AxcLip.EdgeFields
public import CriticalCollapse.Proofs.AxcLip.TransportEstimates
public import CriticalCollapse.Proofs.AxcLip.Constants

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.299):
the reconstruction restricts to the prescribed radius data on both edges. -/
theorem reconstructedR_edges {e : Edges} {ηe a b E₀ η : ℝ}
    (he : HasEdgeData e ηe a b E₀) (U : Input η) (x y : ℝ) :
    reconstructedR e U (x, 0) = e.r₁ x ∧ reconstructedR e U (0, y) = e.r₂ y := by
  simp [reconstructedR, rectangleIntegral, he.r₁_corner, he.r₂_corner]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 3, L.307):
the prescribed incoming radius is nonnegative and bounded by r_U. -/
theorem incoming_radius_bounds {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    0 ≤ e.r₁ z.1 ∧ e.r₁ z.1 ≤ reconstructedR e U z := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have hn := R.nonneg (show (z.1, 0) ∈ quadrant η from ⟨hz.1, h0⟩)
  have hb := (R.edge_le hz.1 hz.2).2
  change 0 ≤ reconstructedR e U (z.1, 0) at hn
  change reconstructedR e U (z.1, 0) ≤ reconstructedR e U z at hb
  rw [(reconstructedR_edges he U z.1 z.2).1] at hn hb
  exact ⟨hn, hb⟩

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 3, L.307):
the prescribed outgoing radius is nonnegative and bounded by r_U. -/
theorem outgoing_radius_bounds {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    0 ≤ e.r₂ z.2 ∧ e.r₂ z.2 ≤ reconstructedR e U z := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have hn := R.nonneg (show (0, z.2) ∈ quadrant η from ⟨h0, hz.2⟩)
  have hb := (R.edge_le hz.1 hz.2).1
  change 0 ≤ reconstructedR e U (0, z.2) at hn
  change reconstructedR e U (0, z.2) ≤ reconstructedR e U z at hb
  rw [(reconstructedR_edges he U z.1 z.2).2] at hn hb
  exact ⟨hn, hb⟩

/-- The incoming edge field in the actual reduced map, CTMAIN-ORDER
§B.4 L.301, bundled using the proved reconstruction geometry. -/
noncomputable def incomingEdge {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) : Field η :=
  edgeField (reconstructedRadius he hη hηe U hU hgeo)
    (fun z => e.r₁ z.1) (fun z => e.p₁ z.1)
    (he.r₁_regular.continuousOn.comp continuous_fst.continuousOn
      (fun _ hz => ⟨hz.1.1, hz.1.2.trans hηe⟩))
    ((edge_p₁_continuous he).comp continuous_fst.continuousOn
      (fun _ hz => ⟨hz.1.1, hz.1.2.trans hηe⟩))
    (by linarith [he.bound_one])
    (fun _ hz => he.p₁_bound _ ⟨hz.1.1, hz.1.2.trans hηe⟩)
    (fun _ hz => (incoming_radius_bounds he hη hηe U hU hgeo hz).2)

/-- The outgoing edge field in the actual reduced map, CTMAIN-ORDER
§B.4 L.300, bundled using the proved reconstruction geometry. -/
noncomputable def outgoingEdge {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) : Field η :=
  edgeField (reconstructedRadius he hη hηe U hU hgeo)
    (fun z => e.r₂ z.2) (fun z => e.q₂ z.2)
    (he.r₂_regular.continuousOn.comp continuous_snd.continuousOn
      (fun _ hz => ⟨hz.2.1, hz.2.2.trans hηe⟩))
    ((edge_q₂_continuous he).comp continuous_snd.continuousOn
      (fun _ hz => ⟨hz.2.1, hz.2.2.trans hηe⟩))
    (by linarith [he.bound_one])
    (fun _ hz => he.q₂_bound _ ⟨hz.2.1, hz.2.2.trans hηe⟩)
    (fun _ hz => (outgoing_radius_bounds he hη hηe U hU hgeo hz).2)

/-- Q_U as a bounded continuous field, CTMAIN-ORDER §B.4 L.300. -/
noncomputable def qReduced {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) : Field η :=
  outgoingEdge he hη hηe U hU hgeo +
    qField (reconstructedRadius he hη hηe U hU hgeo) U.p

/-- The scalar component of Phi(U), CTMAIN-ORDER §B.4 L.301. -/
noncomputable def pReduced {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) : Field η :=
  incomingEdge he hη hηe U hU hgeo +
    pField (reconstructedRadius he hη hηe U hU hgeo) (qReduced he hη hηe U hU hgeo)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.300):
the bundled eliminated scalar is exactly the source reduced Q_U. -/
theorem qReduced_apply {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) (z : Domain η) :
    qReduced he hη hηe U hU hgeo z = reducedQ e U ⟨z.1, z.2⟩ := rfl

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.300-L.301):
the zero representative used in the second transport is exactly the source one. -/
theorem representative_qReduced {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) :
    representative (qReduced he hη hηe U hU hgeo) = reducedQRepresentative e U := by
  classical
  funext z
  unfold representative reducedQRepresentative
  split
  · exact qReduced_apply he hη hηe U hU hgeo _
  · rfl

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.301):
the bundled scalar output equals the scalar component of the original Phi. -/
theorem pReduced_apply {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) (z : Domain η) :
    pReduced he hη hηe U hU hgeo z = (phi e Λ U ⟨z.1, z.2⟩).2.2 := by
  change Real.sqrt (e.r₁ z.1.1 / reconstructedR e U z.1) * e.p₁ z.1.1 +
    pField (reconstructedRadius he hη hηe U hU hgeo) (qReduced he hη hηe U hU hgeo) z = _
  rw [pField_apply, representative_qReduced]
  rfl

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 3, L.307):
the actual eliminated field satisfies the stated Pi_Q bound. -/
theorem qReduced_norm_le {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) :
    ‖qReduced he hη hηe U hU hgeo‖ ≤ qBound E₀ (slopeGamma a b) PiBound := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  have heQ : ‖outgoingEdge he hη hηe U hU hgeo‖ ≤ E₀ := edgeField_norm_le R _ _ _ _ _ _ _
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)
  have ht := qField_norm_le R hγ (le_max_left _ _) U.p
  have h := norm_add_le (outgoingEdge he hη hηe U hU hgeo) (qField R U.p)
  change ‖outgoingEdge he hη hηe U hU hgeo + qField R U.p‖ ≤ _
  unfold qBound
  nlinarith [mul_le_mul_of_nonneg_left hU.2.2 (by positivity : 0 ≤ 2 * slopeGamma a b)]

end CriticalCollapse.AxcLip
