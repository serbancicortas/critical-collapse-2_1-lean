module

public import CriticalCollapse.Proofs.Rrx294.RenormalizedLapse
public import CriticalCollapse.Proofs.Rrx294.CoordinateComparison

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory GammaCe Rrx294

/-- Source L.2686 and L.2692: the outgoing derivative in the renormalized
coordinate, pulled back to the original closed cone interval. -/
noncomputable def outgoingDerivative (eps a T : ℝ) (gammaTrace : ℝ → ℝ)
    (S : Set ℝ) (f : ℝ → ℝ) (V : ℝ) : ℝ :=
  ((2*T^a/gammaTrace V)^(eps*(2-eps)))⁻¹ * derivWithin f S V

/-- Graph node P:region-ii-epsilon-part-2-proposition#renormalized-coordinate
(source L.2681-L.2695): differentiating the landed identity for the actual
metric lapses gives the bad lapse relation, within the closed source cone. -/
theorem renormalizedCoordinate_badRelation {uEnd eps Λ vC VC V0 V : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hV : V ∈ Icc VC V0) :
    derivWithin (fun x => Real.log (E.OmegaEpsSq (uEnd,x))) (Icc VC V0) V =
      derivWithin (fun x => Real.log (E.OmegaSq (uEnd,x))) (Icc VC V0) V -
        eps*(2-eps)*derivWithin
          (fun x => Real.log (E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
          (Icc VC V0) V := by
  have hO := trace_hasDerivWithinAt E.cone
    (E.solution.2.2.1.differentiableOn (by norm_num) _ (E.cone V hV))
  have hOE := trace_hasDerivWithinAt E.coneEps
    (E.solutionEps.2.2.1.differentiableOn (by norm_num) _ (E.coneEps V hV))
  have hOp := E.solution.2.2.2.2.2.1 _ (E.cone V hV)
  have hOEp := E.solutionEps.2.2.2.2.2.1 _ (E.coneEps V hV)
  have hlogO := hO.log hOp.ne'
  have hlogOE := hOE.log hOEp.ne'
  have hg := solution_logGamma_derivative E.solution E.cone E.dRadius_pos hV
  have heq := ((hlogO.sub (hg.const_mul (eps*(2-eps)))).add_const
    (eps*(2-eps)*Real.log 2)).congr_of_mem
      (fun x hx => rrP_actualLapseLogRelation E hx) hV
  have hu := uniqueDiffOn_Icc E.hVCV0 V hV
  rw [hlogOE.derivWithin hu, hlogO.derivWithin hu, hg.derivWithin hu]
  exact hu.eq_deriv _ hlogOE heq

/-- Graph node P:region-ii-epsilon-part-2-proposition#renormalized-coordinate
(source L.2686): continuity of the literal source Jacobian follows from the
actual solution's Raychaudhuri equation; it is not an extra data premise. -/
theorem renormalizedCoordinate_jacobianContinuous {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0) :
    ContinuousOn (fun x =>
      (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))
      (Icc VC V0) := by
  have hg : ContinuousOn
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) (Icc VC V0) := by
    have hl : ContinuousOn
        (fun x => Real.log (E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
        (Icc VC V0) :=
      fun x hx => (solution_logGamma_derivative E.solution E.cone E.dRadius_pos hx).continuousWithinAt
    apply (Real.continuous_exp.comp_continuousOn hl).congr
    intro x hx
    exact (Real.exp_log (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx)) (E.dRadius_pos x hx))).symm
  have hn : ∀ x ∈ Icc VC V0,
      E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x) ≠ 0 := by
    intro x hx
    exact (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx)) (E.dRadius_pos x hx)).ne'
  apply (continuousOn_const.div hg hn).rpow_const
  intro x hx
  left
  exact (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
    (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone x hx)) (E.dRadius_pos x hx))).ne'

/-- Graph node P:region-ii-epsilon-part-2-proposition#renormalized-coordinate
(source L.2686, L.2690-L.2695): the integral-defined coordinate, actual
transformed metric lapse, and outgoing logarithmic derivative satisfy the
source identities, including the positive-side extension at L.2779.
The last identity is in pullback form, at w=tildeV(V). -/
theorem renormalizedCoordinate {uEnd eps Λ vC VC V0 V a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hVC : VC ≤ 0) (hV0 : 0 ≤ V0) (hV : V ∈ Icc VC V0) :
    derivWithin (fun x => Real.log (E.OmegaEpsSq (uEnd,x))) (Icc VC V0) V =
      derivWithin (fun x => Real.log (E.OmegaSq (uEnd,x))) (Icc VC V0) V -
        eps*(2-eps)*derivWithin
          (fun x => Real.log (E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
          (Icc VC V0) V ∧
    tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) V =
      ∫ x in (0 : ℝ)..V,
        (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)) ∧
    E.OmegaEpsSq (uEnd,V) /
      (2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)) =
      |uEnd|^(-a*eps*(2-eps))*E.OmegaSq (uEnd,V) ∧
    outgoingDerivative eps a |uEnd|
        (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) (Icc VC V0)
        (fun x => Real.log (E.OmegaEpsSq (uEnd,x) /
          (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps)))) V =
      ((2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)))⁻¹ *
        derivWithin (fun x => Real.log (E.OmegaSq (uEnd,x))) (Icc VC V0) V ∧
    HasDerivWithinAt
      (tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
      ((2*|uEnd|^a/(E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)))^(eps*(2-eps)))
      (Icc VC V0) V := by
  have hT : 0 < |uEnd| := abs_pos.mpr D.ha.ne
  have hOp := E.solution.2.2.2.2.2.1 _ (E.cone V hV)
  have hlogO := (trace_hasDerivWithinAt E.cone
    (E.solution.2.2.1.differentiableOn (by norm_num) _ (E.cone V hV))).log hOp.ne'
  have hscale : ∀ x ∈ Icc VC V0,
      Real.log (E.OmegaEpsSq (uEnd,x) /
        (2*|uEnd|^a/(E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))^(eps*(2-eps))) =
        Real.log (|uEnd|^(-a*eps*(2-eps))) + Real.log (E.OmegaSq (uEnd,x)) := by
    intro x hx
    rw [rrP_actualLapseNormalization E hx hT,
      Real.log_mul (Real.rpow_pos_of_pos hT _).ne'
        (E.solution.2.2.2.2.2.1 _ (E.cone x hx)).ne']
  have hder := (hlogO.const_add (Real.log (|uEnd|^(-a*eps*(2-eps))))).congr_of_mem
    (fun x hx => hscale x hx) hV
  refine ⟨renormalizedCoordinate_badRelation E hV, rfl,
    rrP_actualLapseNormalization E hV hT, ?_, ?_⟩
  · unfold outgoingDerivative
    rw [hder.derivWithin (uniqueDiffOn_Icc E.hVCV0 V hV),
      hlogO.derivWithin (uniqueDiffOn_Icc E.hVCV0 V hV)]
  · have hF := renormalizedCoordinate_jacobianContinuous (a := a) E
    let : Fact (V ∈ Icc VC V0) := ⟨hV⟩
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · apply ContinuousOn.intervalIntegrable
      exact hF.mono (uIcc_subset_Icc ⟨hVC,hV0⟩ hV)
    · exact hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc V
    · exact hF V hV

/-- Graph node P:region-ii-epsilon-part-2-proposition#renormalized-coordinate
(source L.2686-L.2695): the literal coordinate is strictly increasing on the
entire source interval, so its pulled-back differential is an actual outgoing
coordinate differential. The normalization at zero is also exact. -/
theorem renormalizedCoordinate_strictMono {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (hVC : VC ≤ 0) (hV0 : 0 ≤ V0) :
    StrictMonoOn
      (tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)))
      (Icc VC V0) ∧
    tildeV eps a |uEnd| (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x)) 0 = 0 := by
  have hd := fun (x : ℝ) (hx : x ∈ Icc VC V0) =>
    (renormalizedCoordinate (a := a) (V := x) E hVC hV0 hx).2.2.2.2
  constructor
  · apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc VC V0)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    intro x hx
    have hp := E.cone x (interior_subset hx)
    apply Real.rpow_pos_of_pos
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _))
      (div_pos (E.solution.2.2.2.2.2.1 _ hp) (E.dRadius_pos x (interior_subset hx)))
  · simp [tildeV]

end CriticalCollapse.RrChainC
