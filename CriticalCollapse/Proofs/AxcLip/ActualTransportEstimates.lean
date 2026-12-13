module

public import CriticalCollapse.Proofs.AxcLip.ReducedTransport

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.318-L.319):
the actual reconstructed reduced transports satisfy both source Lipschitz
estimates, with no transport or coefficient estimate assumed as an input. -/
theorem gtAxcLipschitz_scalar_estimates {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U V : Input η) (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) :
    ‖qReduced he hη hηe U hU hgeo - qReduced he hη hηe V hV hgeo‖ ≤
      2 * slopeGamma a b * ‖U.p - V.p‖ +
        (E₀ + 6 * slopeGamma a b * PiBound) * η * ‖U.gr - V.gr‖ / slopeMin a b ∧
    ‖pReduced he hη hηe U hU hgeo - pReduced he hη hηe V hV hgeo‖ ≤
      (2 / 3) * ‖U.p - V.p‖ +
        transportConstant E₀ (slopeGamma a b) PiBound * η * ‖U.gr - V.gr‖ / slopeMin a b := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  let S := reconstructedRadius he hη hηe V hV hgeo
  let d := ‖U.gr - V.gr‖
  have hm : 0 < slopeMin a b := lt_min he.a_pos he.b_pos
  have hmb : slopeMin a b ≤ b := min_le_right _ _
  have hma : slopeMin a b ≤ a := min_le_left _ _
  have hΔr : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d := by
    intro z hz
    exact reconstructedR_sub_le hη.le e U V hz.1.1 hz.2.1
  have hΔA : ∀ z ∈ quadrant η, |radiusA η R.r z - radiusA η S.r z| ≤ z.1 * d := by
    intro z hz
    change |radiusA η (reconstructedR e U) z - radiusA η (reconstructedR e V) z| ≤ _
    rw [reconstructedR_A he hη hηe U hz, reconstructedR_A he hη hηe V hz]
    exact coefficientA_sub_le hη.le e ηe U V hz.1.1
  have hΔB : ∀ z ∈ quadrant η, |radiusB η R.r z - radiusB η S.r z| ≤ z.2 * d := by
    intro z hz
    change |radiusB η (reconstructedR e U) z - radiusB η (reconstructedR e V) z| ≤ _
    rw [reconstructedR_B he hη hηe U hz, reconstructedR_B he hη hηe V hz]
    exact coefficientB_sub_le hη.le e ηe U V hz.2.1
  have heP : ‖incomingEdge he hη hηe U hU hgeo - incomingEdge he hη hηe V hV hgeo‖ ≤
      E₀ * η * d / slopeMin a b := by
    unfold incomingEdge
    exact edgeField_radius_norm_le R S hm hmb (norm_nonneg _) _ _ _ _ _ _
      (fun z hz => (incoming_radius_bounds he hη hηe U hU hgeo hz).1) _ _ hΔr
  have heQ : ‖outgoingEdge he hη hηe U hU hgeo - outgoingEdge he hη hηe V hV hgeo‖ ≤
      E₀ * η * d / slopeMin a b := by
    unfold outgoingEdge
    exact edgeField_radius_norm_le R S hm hmb (norm_nonneg _) _ _ _ _ _ _
      (fun z hz => (outgoing_radius_bounds he hη hηe U hU hgeo hz).1) _ _ hΔr
  have h := reduced_transport_difference R S hm hma hmb (slopeGamma_one_le he.a_pos he.b_pos)
    (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hΔr hΔA hΔB U.p V.p
    (incomingEdge he hη hηe U hU hgeo) (incomingEdge he hη hηe V hV hgeo)
    (outgoingEdge he hη hηe U hU hgeo) (outgoingEdge he hη hηe V hV hgeo)
    hV.2.2 heP heQ (qReduced_norm_le he hη hηe V hV hgeo)
  simpa only [qReduced, pReduced, transportConstant, d, R, S] using h

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 3, L.307):
the exact affine scalar output bound uses the two-step constant 2/3. -/
theorem pReduced_norm_le {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) :
    ‖pReduced he hη hηe U hU hgeo‖ ≤
      (1 + 2 * slopeGamma a b) * E₀ + (2 / 3) * PiBound := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  let eP := incomingEdge he hη hηe U hU hgeo
  let eQ := outgoingEdge he hη hηe U hU hgeo
  have hP : ‖eP‖ ≤ E₀ := edgeField_norm_le R _ _ _ _ _ _ _
  have hQ : ‖eQ‖ ≤ E₀ := edgeField_norm_le R _ _ _ _ _ _ _
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)
  have hT := pField_norm_le R hγ (le_max_right _ _) eQ
  have hK := pField_qField_norm_le R U.p
  have h := norm_add_le eP (pField R eQ + pField R (qField R U.p))
  have h' := norm_add_le (pField R eQ) (pField R (qField R U.p))
  have hE := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 2 * slopeGamma a b)
  have hPi := mul_le_mul_of_nonneg_left hU.2.2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  change ‖eP + pField R (eQ + qField R U.p)‖ ≤ _
  rw [pField_add]
  nlinarith

end CriticalCollapse.AxcLip
