module

public import CriticalCollapse.Proofs.AxcLip.Lipschitz

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the bundled exponential has the exact source e_* norm bound. -/
theorem exponentField_norm_le {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U) (hω : G * η ^ 2 ≤ 1) :
    ‖exponentField he hη hηe U hU hω‖ ≤ expBound E₀ := by
  apply (BoundedContinuousFunction.norm_le (Real.exp_nonneg _)).2
  intro z
  change ‖Real.exp (reconstructedOmega e U z.1)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact reconstructed_exp_le he hηe hU hω z.2.1

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the bundled radius has the source bound 2(a+b). -/
theorem radiusField_norm_le {η a b : ℝ} (R : AxcK3Verified.Radius η a b (1 / 50)) (hη1 : η ≤ 1) :
    ‖radiusField R hη1‖ ≤ 2 * (a + b) := by
  have ha := R.a_pos
  have hb := R.b_pos
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  change ‖R.r z.1‖ ≤ _
  simpa only [Real.norm_eq_abs] using radius_abs_le R hη1 z.2.1

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 3, L.307):
the actual reduced map sends the ball into itself for the source choices
of Pi and G (the displayed inequalities allow larger bounds as well). -/
theorem reducedPhi_inBall {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) (hη1 : η ≤ 1) (hω : G * η ^ 2 ≤ 1)
    (hPi : 3 * (1 + 2 * slopeGamma a b) * E₀ ≤ PiBound)
    (hG : sourceBound a b E₀ |Λ| (slopeGamma a b) PiBound ≤ G) :
    InBall PiBound G (reducedPhi he hη hηe Λ U hU hgeo hη1 hω) := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  let eU := exponentField he hη hηe U hU hω
  let rU := radiusField R hη1
  let qU := qReduced he hη hηe U hU hgeo
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have he0 : 0 ≤ expBound E₀ := Real.exp_nonneg _
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)
  have hP0 : 0 ≤ PiBound := (norm_nonneg U.p).trans hU.2.2
  have hQ0 : 0 ≤ qBound E₀ (slopeGamma a b) PiBound := by unfold qBound; positivity
  have heN := exponentField_norm_le he hη hηe U hU hω
  have hrN := radiusField_norm_le R hη1
  have hqN := qReduced_norm_le he hη hηe U hU hgeo
  have hcoef : 0 ≤ |Λ| / 2 := by positivity
  have hLe : 0 ≤ |Λ| * expBound E₀ := mul_nonneg (abs_nonneg _) he0
  have ha := he.a_pos
  have hb := he.b_pos
  have hPQ : 0 ≤ PiBound * qBound E₀ (slopeGamma a b) PiBound := mul_nonneg hP0 hQ0
  unfold sourceBound at hG
  refine ⟨?_, ?_, ?_⟩
  · change ‖(|Λ| / 2) • (eU * rU)‖ ≤ G
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
    have h := (norm_mul_le eU rU).trans (mul_le_mul heN hrN (norm_nonneg _) he0)
    have h' := mul_le_mul_of_nonneg_left h hcoef
    nlinarith [mul_nonneg hLe (by linarith : 0 ≤ 1 + a + b)]
  · change ‖U.p * qU + (|Λ| / 2) • eU‖ ≤ G
    have h1 := norm_add_le (U.p * qU) ((|Λ| / 2) • eU)
    have h2 := (norm_mul_le U.p qU).trans (mul_le_mul hU.2.2 hqN (norm_nonneg _) hP0)
    have h3 : ‖(|Λ| / 2) • eU‖ ≤ |Λ| / 2 * expBound E₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
      exact mul_le_mul_of_nonneg_left heN hcoef
    nlinarith [mul_nonneg hLe (by linarith : 0 ≤ (1 / 2 : ℝ) + a + b)]
  · have h := pReduced_norm_le he hη hηe U hU hgeo
    change ‖pReduced he hη hηe U hU hgeo‖ ≤ PiBound
    nlinarith

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 3, L.307):
Phi is a self-map of precisely the ball with the source's prescribed Pi,G. -/
theorem gtAxcLipschitz_maps_ball {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ))
    (U : Input η) (hU : InBall (existencePi a b E₀) (existenceG a b E₀ Λ) U) :
    let hG := existenceG_pos he.a_pos he.b_pos (by linarith [he.bound_one]) hΛ
    InBall (existencePi a b E₀) (existenceG a b E₀ Λ) (phiAtSize he hη hG Λ hsmall U hU) := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hG : 0 < existenceG a b E₀ Λ := existenceG_pos he.a_pos he.b_pos hE hΛ
  have hs := etaL_admissible hE hG hη.le hsmall
  exact reducedPhi_inBall he hη hs.1 U hU hs.2.2.1 hs.2.1 hs.2.2.2 le_rfl le_rfl

end CriticalCollapse.AxcLip
