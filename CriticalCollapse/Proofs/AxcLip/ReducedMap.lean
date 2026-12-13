module

public import CriticalCollapse.Proofs.AxcLip.ActualTransportEstimates
public import CriticalCollapse.Proofs.AxcLip.SourceEstimates

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the radius on the ball is bounded by 2(a+b) when eta is at most one. -/
theorem radius_abs_le {η a b : ℝ} (R : Radius η a b (1 / 50)) (hη1 : η ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) : |R.r z| ≤ 2 * (a + b) := by
  rw [abs_of_nonneg (R.nonneg hz)]
  have h := (R.linear_bounds hz.1 hz.2).2
  change R.r z ≤ (1 + (1 / 50 : ℝ)) * (b * z.1 + a * z.2) at h
  have hx := mul_le_mul_of_nonneg_left (hz.1.2.trans hη1) R.b_pos.le
  have hy := mul_le_mul_of_nonneg_left (hz.2.2.trans hη1) R.a_pos.le
  nlinarith [R.a_pos, R.b_pos]

/-- The reconstructed radius as a bounded continuous punctured field,
CTMAIN-ORDER §B.4 steps 1-2 L.299,L.305. -/
noncomputable def radiusField {η a b : ℝ} (R : Radius η a b (1 / 50)) (hη1 : η ≤ 1) : Field η :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z : Domain η => R.r z.1)
    (R.regular.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2.1))
    (2 * (a + b)) (fun z => by simpa only [Real.norm_eq_abs] using radius_abs_le R hη1 z.2.1)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 1, L.299):
the reconstructed omega is C1 on the closed quadrant. -/
theorem reconstructedOmega_contDiffOn {e : Edges} {η ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe) (U : Input η) :
    ContDiffOn ℝ 1 (reconstructedOmega e U) (quadrant η) := by
  have hx : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => e.ω₁ z.1) (quadrant η) :=
    he.ω₁_regular.comp contDiffOn_fst (fun _ hz => ⟨hz.1.1, hz.1.2.trans hηe⟩)
  have hy : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => e.ω₂ z.2) (quadrant η) :=
    he.ω₂_regular.comp contDiffOn_snd (fun _ hz => ⟨hz.2.1, hz.2.2.trans hηe⟩)
  exact ((hx.add hy).sub contDiffOn_const).add (rectangleIntegral_contDiffOn hη
    (representative_measurable hη.le U.gω) (representative_sourceField U.gω).1
    (representative_abs_le_norm U.gω))

/-- exp(omega_U) in the punctured bounded-continuous space, CTMAIN-ORDER
§B.4 L.301,L.305, with the proved e_* bound. -/
noncomputable def exponentField {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U) (hω : G * η ^ 2 ≤ 1) : Field η :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Domain η => Real.exp (reconstructedOmega e U z.1))
    ((Real.continuous_exp.comp_continuousOn (reconstructedOmega_contDiffOn he hη hηe U).continuousOn).comp_continuous
      continuous_subtype_val (fun z => z.2.1))
    (expBound E₀) (fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact reconstructed_exp_le he hηe hU hω z.2.1)

/-- The genuine bounded-continuous reduced map Phi, CTMAIN-ORDER §B.4
L.299-L.301. All output regularity and boundedness are proved in the
constructors, rather than supplied as premises. -/
noncomputable def reducedPhi {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (Λ : ℝ) (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) (hη1 : η ≤ 1)
    (hω : G * η ^ 2 ≤ 1) : Input η where
  gr := (|Λ| / 2) • (exponentField he hη hηe U hU hω *
    radiusField (reconstructedRadius he hη hηe U hU hgeo) hη1)
  gω := U.p * qReduced he hη hηe U hU hgeo + (|Λ| / 2) • exponentField he hη hηe U hU hω
  p := pReduced he hη hηe U hU hgeo

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.301):
the bundled map has exactly the original pointwise Phi formula. -/
theorem reducedPhi_apply {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (Λ : ℝ) (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) (hη1 : η ≤ 1)
    (hω : G * η ^ 2 ≤ 1) (z : Domain η) :
    ((reducedPhi he hη hηe Λ U hU hgeo hη1 hω).gr z,
      (reducedPhi he hη hηe Λ U hU hgeo hη1 hω).gω z,
      (reducedPhi he hη hηe Λ U hU hgeo hη1 hω).p z) = phi e Λ U ⟨z.1, z.2⟩ := by
  apply Prod.ext
  · change |Λ| / 2 * (Real.exp (reconstructedOmega e U z.1) * reconstructedR e U z.1) =
      |Λ| / 2 * Real.exp (reconstructedOmega e U z.1) * reconstructedR e U z.1
    ring
  · apply Prod.ext
    · change U.p z * qReduced he hη hηe U hU hgeo z +
        |Λ| / 2 * Real.exp (reconstructedOmega e U z.1) = _
      rw [qReduced_apply]
      rfl
    · exact pReduced_apply he hη hηe U hU hgeo z

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.320-L.321):
the reconstructed exponential obeys its source difference estimate in norm. -/
theorem exponentField_sub_norm_le {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U V : Input η) (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hω : G * η ^ 2 ≤ 1) :
    ‖exponentField he hη hηe U hU hω - exponentField he hη hηe V hV hω‖ ≤
      expBound E₀ * η ^ 2 * ‖U.gω - V.gω‖ := by
  have he0 : 0 ≤ expBound E₀ := Real.exp_nonneg _
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  change |Real.exp (reconstructedOmega e U z.1) - Real.exp (reconstructedOmega e V z.1)| ≤ _
  exact reconstructed_exp_sub_le he hηe hU hV hω z.2.1

end CriticalCollapse.AxcLip
