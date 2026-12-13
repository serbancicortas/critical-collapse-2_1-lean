module

public import CriticalCollapse.Proofs.Rrx294.CoordinateComparison
public import CriticalCollapse.Proofs.Rrx294.RenormalizedLapse

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GammaCe Rrx294 DoubleNull

/-- Graph node RR-P, P6 (P63-65-RERUNS L147–159): the literal
coordinate integrand is continuous up to both endpoints, using only the
actual source solution and its positive outgoing radius derivative. -/
theorem rrP_actualCoordinateIntegrandContinuous {u eps a Λ vC VC V0 T : ℝ}
    {D : NonCollapsingInteriorData u eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0) (hT : 0 < T) (hV0 : 0 ≤ V0) :
    ContinuousOn (fun V => (2*T^a/(E.OmegaSq (u,V)/
      partialV E.domain E.radius (u,V)))^(eps*(2-eps))) (Icc VC 0) := by
  let g := fun V => E.OmegaSq (u,V)/partialV E.domain E.radius (u,V)
  have hcone : MapsTo (fun V : ℝ => (u,V)) (Icc VC 0) E.domain :=
    fun V hV => E.cone V ⟨hV.1,hV.2.trans hV0⟩
  have hpath : ContinuousOn (fun V : ℝ => (u,V)) (Icc VC 0) := by fun_prop
  have hr : ContDiffOn ℝ 1 (partialV E.domain E.radius) E.domain :=
    contDiffOn_partialV (E.solution.2.2.2.1.of_le (by norm_num)) E.solution.2.1
  have hg : ContinuousOn g (Icc VC 0) :=
    (E.solution.2.2.1.continuousOn.comp hpath hcone).div
      (hr.continuousOn.comp hpath hcone)
      (fun V hV => (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩).ne')
  have hgp (V : ℝ) (hV : V ∈ Icc VC 0) : 0 < g V :=
    div_pos (E.solution.2.2.2.2.2.1 _ (hcone hV))
      (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩)
  have hbase : ContinuousOn (fun V => 2*T^(a)/g V) (Icc VC 0) :=
    continuousOn_const.div hg (fun V hV => (hgp V hV).ne')
  have hbp (V : ℝ) (hV : V ∈ Icc VC 0) : 0 < 2*T^(a)/g V := by
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hT _)) (hgp V hV)
  have hF : ContinuousOn (fun V => (2*T^(a)/g V)^(eps*(2-eps))) (Icc VC 0) :=
    hbase.rpow_const (fun V hV => Or.inl (hbp V hV).ne')
  exact hF

/-- Graph node RR-P, P6/P6-prime (P63-65-RERUNS L147–159):
the integral chart built from the actual source quotient lapse has the
literal positive Jacobian and exactly normalizes the prescribed lapse.
Continuity of the integrand is derived from the source solution, including
at V=0; no separate regularity assumption on the quotient is used. -/
theorem rrP_actualCoordinateNormalization {eps c Λ vC VC V0 : ℝ}
    (D : NonCollapsingInteriorData (Elem.uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (hVC : VC < 0) (hV0 : 0 ≤ V0) :
    let T := |Elem.uEps eps|
    let g := fun V => E.OmegaSq (Elem.uEps eps,V) /
      partialV E.domain E.radius (Elem.uEps eps,V)
    let w := tildeV eps (c^2) T g
    ∀ V ∈ Icc VC 0,
      HasDerivWithinAt w ((2*T^(c^2)/g V)^(eps*(2-eps))) (Icc VC 0) V ∧
      derivWithin w (Icc VC 0) V = (2*T^(c^2)/g V)^(eps*(2-eps)) ∧
      0 < derivWithin w (Icc VC 0) V ∧
      E.OmegaEpsSq (Elem.uEps eps,V) / derivWithin w (Icc VC 0) V =
        T^(-(c^2)*eps*(2-eps))*E.OmegaSq (Elem.uEps eps,V) := by
  intro T g w
  have hT : 0 < T := abs_pos.mpr (Elem.uEps_neg heps).ne
  have hF := rrP_actualCoordinateIntegrandContinuous (a := c^2) E hT hV0
  have hbp (V : ℝ) (hV : V ∈ Icc VC 0) : 0 < 2*T^(c^2)/g V := by
    apply div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hT _))
    exact div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V ⟨hV.1,hV.2.trans hV0⟩))
      (E.dRadius_pos V ⟨hV.1,hV.2.trans hV0⟩)
  intro V hV
  have hd := tildeV_derivWithin hVC hV hF
  refine ⟨tildeV_hasDerivWithinAt hV hF,hd,?_,?_⟩
  · rw [hd]
    exact Real.rpow_pos_of_pos (hbp V hV) _
  · rw [hd]
    exact rrP_actualLapseNormalization E ⟨hV.1,hV.2.trans hV0⟩ hT

/-- Graph node RR-P, P6 (P63-65-RERUNS L147–159): the actual
quotient-lapse C0 weight implies both coordinate and Jacobian comparisons
on the closed negative source interval, with one explicit pair of constants.
Applying this implication to the source solution still requires the full C0
estimate to discharge the displayed weight premise. -/
theorem rrP_actualCoordinateComparison {eps c Λ vC VC V0 A m : ℝ}
    (D : NonCollapsingInteriorData (Elem.uEps eps) eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (heps : 0 < eps) (heps1 : eps < 1) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hVC1 : |VC| ≤ 1) (hA : 1 ≤ A) (hm : 0 ≤ m)
    (hC0 : ∀ V ∈ Icc VC 0,
      A⁻¹*(|Elem.uEps eps|^(c^2+2)+|V|^m) ≤
        2*|Elem.uEps eps|^(c^2)/(E.OmegaSq (Elem.uEps eps,V)/
          partialV E.domain E.radius (Elem.uEps eps,V)) ∧
      2*|Elem.uEps eps|^(c^2)/(E.OmegaSq (Elem.uEps eps,V)/
          partialV E.domain E.radius (Elem.uEps eps,V)) ≤
        2*A*(|Elem.uEps eps|^(c^2+2)+|V|^m)) :
    let g := fun V => E.OmegaSq (Elem.uEps eps,V)/
      partialV E.domain E.radius (Elem.uEps eps,V)
    let w := tildeV eps (c^2) |Elem.uEps eps| g
    ∀ V ∈ Icc VC 0,
      A⁻¹*(4 : ℝ)^(-(c^2+2)) ≤ derivWithin w (Icc VC 0) V ∧
      derivWithin w (Icc VC 0) V ≤ 4*A ∧
      A⁻¹*(4 : ℝ)^(-(c^2+2))*|V| ≤ |w V| ∧ |w V| ≤ 4*A*|V| := by
  intro g w
  have hT : 0 < |Elem.uEps eps| := abs_pos.mpr (Elem.uEps_neg heps).ne
  have hT1 : |Elem.uEps eps| ≤ 1 := by
    rw [Elem.abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr heps).le)
  have hF := rrP_actualCoordinateIntegrandContinuous (a := c^2) E hT hV0
  exact rrP_negativeCoordinateComparison hA hT hT1 (by positivity) hm heps heps1
    (NCAsym.uEpsChoice eps heps).2 hVC hVC1 hF hC0

end CriticalCollapse.RrChainA
