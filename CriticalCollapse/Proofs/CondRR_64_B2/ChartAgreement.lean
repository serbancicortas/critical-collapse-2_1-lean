module

public import CriticalCollapse.Proofs.FrontierSIDES.ChartSlabs
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.RrChainC.MatchingConeChartAgreement
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set GammaCe RrChainA RrChainB RrChainC FrontierSIDES NCData EpsChainB Prio12 Elem

/-- The perturbed radius trace determines the corrected outgoing chart.
Its inverse at an attained label is also independent of the lower endpoint
of the interval used to define the inverse. -/
theorem rr64B2_coneChartAgreement {a b eps Λ m : ℝ}
    (D E : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    (hr : EqOn (fun v => D.radiusEps (a,v)) (fun v => E.radiusEps (a,v)) (Icc a b)) :
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let H₁ := conePowerAnomaly D m
    let H₂ := conePowerAnomaly E m
    let χ₁ := renormalizedV H₁ (P b)
    let χ₂ := renormalizedV H₂ (P b)
    EqOn H₁ H₂ (Iic (P b)) ∧ EqOn χ₁ χ₂ (Iic (P b)) ∧
    ∀ {z₁ z₂ V : ℝ}, z₁ ≤ P a → z₂ ≤ P a → V ∈ Icc z₁ (P b) → V ∈ Icc z₂ (P b) →
      Function.invFunOn χ₁ (Icc z₁ (P b)) (χ₁ V) = V ∧
      Function.invFunOn χ₂ (Icc z₂ (P b)) (χ₁ V) = V := by
  intro P H₁ H₂ χ₁ χ₂
  have hRad : EqOn (fun v => D.radius (a,v)) (fun v => E.radius (a,v)) (Icc a b) := by
    intro v hv
    exact (D.radius_data v hv).symm.trans ((hr hv).trans (E.radius_data v hv))
  have hDer : EqOn (fun v => partialV D.domain D.radius (a,v))
      (fun v => partialV E.domain E.radius (a,v)) (Icc a b) := by
    intro v hv
    have h₁ := trace_hasDerivWithinAt D.cone
      (D.solution.2.2.2.1.differentiableOn (by norm_num) (a,v) (D.cone v hv))
    have h₂ := trace_hasDerivWithinAt E.cone
      (E.solution.2.2.2.1.differentiableOn (by norm_num) (a,v) (E.cone v hv))
    exact (uniqueDiffOn_Icc D.hab v hv).eq_deriv _ h₁ (h₂.congr_of_mem hRad hv)
  let A (S : NonCollapsingSolutionData a b eps Λ) (V : ℝ) :=
    eps*(2-eps)*Real.log (2*partialV S.domain S.radius (a,outgoingPowerInverse m (max (P a) V)))
  have hClip (S : NonCollapsingSolutionData a b eps Λ) : conePowerAnomaly S m = A S := by
    funext V
    by_cases h : P a < V
    · change (if P a < V then _ else _) = _
      rw [ite_eq_left h]
      simp only [A, max_eq_right h.le]
    · change (if P a < V then _ else _) = _
      rw [ite_eq_right h]
      simp only [A, max_eq_left (le_of_not_gt h)]
      rfl
  obtain ⟨hH, hχ, _⟩ := rrF1T2_matchingConeChartAgreement D E hb hm hDer
  have hA : EqOn H₁ H₂ (Iic (P b)) := by
    simpa only [H₁, H₂, hClip] using hH
  have hC : EqOn χ₁ χ₂ (Iic (P b)) := by
    simpa only [χ₁, χ₂, H₁, H₂, hClip] using hχ
  refine ⟨hA, hC, ?_⟩
  intro z₁ z₂ V hz₁ hz₂ hV₁ hV₂
  have hMono₁ := (rr64b2Sides_coneChartOrder D hb hm hz₁).2.2
  have hMono₂ := (rr64b2Sides_coneChartOrder E hb hm hz₂).2.2
  exact ⟨hMono₁.injOn.leftInvOn_invFunOn hV₁,
    (hC hV₁.2).symm ▸ hMono₂.injOn.leftInvOn_invFunOn hV₂⟩

/-- The B2 and SIDES corrected labels, inverse physical coordinates and
anomaly values agree at every common attained power label. -/
theorem rr64B2_chartCoordinates {c eps t X Λ z₁ z₂ : ℝ}
    (ha : (cEps c eps)^2 < 1) (hX : X < 0)
    (D E : NonCollapsingSolutionData t X eps Λ)
    (hr : EqOn (fun v => D.radiusEps (t,v)) (fun v => E.radiusEps (t,v)) (Icc t X)) :
    let b := 1-(cEps c eps)^2
    let m := firstStripIndex c eps
    let Q := firstStripPowerV c eps
    let H₁ := conePowerAnomaly D m
    let H₂ := conePowerAnomaly E m
    let χ₁ := renormalizedV H₁ (Q X)
    let χ₂ := renormalizedV H₂ (Q X)
    let J₁ := Icc z₁ (Q X)
    let J₂ := Icc z₂ (Q X)
    let i₁ := Function.invFunOn χ₁ J₁
    let i₂ := Function.invFunOn χ₂ J₂
    z₁ ≤ Q t → z₂ ≤ Q t → ∀ v < 0, Q v ∈ J₁ → Q v ∈ J₂ →
      let V₁ := χ₁ (negativePowerChart b v)
      let V₂ := χ₂ (Q v)
      V₁ = V₂ ∧ negativePowerChart b⁻¹ (i₁ V₁) = v ∧
        outgoingPowerInverse m (i₂ V₂) = v ∧ H₁ (i₁ V₁) = H₂ (i₂ V₂) := by
  intro b m Q H₁ H₂ χ₁ χ₂ J₁ J₂ i₁ i₂ hz₁ hz₂ v hv hv₁ hv₂ V₁ V₂
  have hb : 0 < b := sub_pos.mpr ha
  have hm : 0 < m := one_div_pos.mpr (mul_pos (by norm_num) hb)
  have hExp : 1/(2*m) = b := firstStripPower_exponent ha
  have hPower : negativePowerChart b v = Q v := by
    change -(-v)^b = -|v|^(1/(2*m))
    rw [hExp, abs_of_neg hv]
  obtain ⟨hH, hChart, hInv⟩ := rr64B2_coneChartAgreement D E hX hm hr
  obtain ⟨hi₁, hi₂⟩ := hInv hz₁ hz₂ hv₁ hv₂
  have hV₁ : V₁ = χ₁ (Q v) := congrArg χ₁ hPower
  have hV₂ : V₂ = χ₁ (Q v) := (hChart hv₁.2).symm
  have hi₁' : i₁ V₁ = Q v := hV₁.symm ▸ hi₁
  have hi₂' : i₂ V₂ = Q v := hV₂.symm ▸ hi₂
  refine ⟨hV₁.trans hV₂.symm, ?_, ?_, ?_⟩
  · rw [hi₁', ← hPower]
    exact negativePowerChart_inverse hb.ne' hv
  · rw [hi₂']
    exact rrF1ChDef_powerInverse_left hm hv
  · rw [hi₁', hi₂']
    exact hH hv₁.2

/-- The clipped anomaly in the audited target has C³ restrictions to
both closed label intervals. Their common endpoint lies strictly below
the outgoing endpoint. -/
theorem rr64B2_sideAnomalyRegularity {c eps t X Λ z : ℝ}
    (ha : (cEps c eps)^2 < 1) (hX : X < 0)
    (source : NonCollapsingSolutionData t X eps Λ) :
    let m := firstStripIndex c eps
    let σ := firstStripPowerV c eps t
    let Vend := firstStripPowerV c eps X
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if σ < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m σ)
    σ < Vend ∧ ContDiffOn ℝ 3 H (Icc z σ) ∧ ContDiffOn ℝ 3 H (Icc σ Vend) := by
  intro m σ Vend H₀ H
  have hm : 0 < m := one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ha))
  have hLabels : σ < Vend := negativePowerLabel_strictMono hm (source.hab.trans hX) hX source.hab
  exact ⟨hLabels, rr64b2Sides_coneAnomalyOnFibre source hX hm hLabels.le (Or.inl le_rfl),
    rr64b2Sides_coneAnomalyOnFibre source hX hm le_rfl (Or.inr le_rfl)⟩

/-- The two chart presentations give the same side set and the same
corrected fields there. The lower inverse endpoints may differ. -/
theorem rr64B2_correctedSideAgreement {c eps t X Λ z₁ z₂ : ℝ}
    (ha : (cEps c eps)^2 < 1) (hX : X < 0)
    (D E : NonCollapsingSolutionData t X eps Λ)
    (hCone : EqOn (fun v => D.radiusEps (t,v)) (fun v => E.radiusEps (t,v)) (Icc t X))
    {S : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΩ : EqOn Ω Ω' S) (hr : EqOn r r' S) (hφ : EqOn φ φ' S) :
    let b := 1-(cEps c eps)^2
    let m := firstStripIndex c eps
    let Q := firstStripPowerV c eps
    let H₁ := conePowerAnomaly D m
    let H₂ := conePowerAnomaly E m
    let χ₁ := renormalizedV H₁ (Q X)
    let χ₂ := renormalizedV H₂ (Q X)
    let J₁ := Icc z₁ (Q X)
    let J₂ := Icc z₂ (Q X)
    let i₁ := Function.invFunOn χ₁ J₁
    let i₂ := Function.invFunOn χ₂ J₂
    let Z₁ := fun p : ℝ × ℝ => (p.1,χ₁ (negativePowerChart b p.2))
    let Z₂ := fun p : ℝ × ℝ => (p.1,χ₂ (Q p.2))
    let w₁ := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ (i₁ q.2))
    let w₂ := fun q : ℝ × ℝ => (q.1,outgoingPowerInverse m (i₂ q.2))
    let L₁ := fun q => Real.log (Ω (w₁ q)/(b*(-(w₁ q).2)^(b-1))*Real.exp (-H₁ (i₁ q.2)))
    let L₂ := fun q => Real.log (Ω' (w₂ q)/((1/(2*m))*(-(w₂ q).2)^(1/(2*m)-1)*
      Real.exp (H₂ (i₂ q.2))))
    z₁ ≤ Q t → z₂ ≤ Q t →
    (∀ p ∈ S, p.2 < 0 ∧ Q p.2 ∈ J₁ ∧ Q p.2 ∈ J₂) →
    EqOn Z₁ Z₂ S ∧ Z₁ '' S = Z₂ '' S ∧
      EqOn (r ∘ w₁) (r' ∘ w₂) (Z₁ '' S) ∧ EqOn (φ ∘ w₁) (φ' ∘ w₂) (Z₁ '' S) ∧
      EqOn L₁ L₂ (Z₁ '' S) := by
  intro b m Q H₁ H₂ χ₁ χ₂ J₁ J₂ i₁ i₂ Z₁ Z₂ w₁ w₂ L₁ L₂ hz₁ hz₂ hRange
  have coords (p : ℝ × ℝ) (hp : p ∈ S) :=
    rr64B2_chartCoordinates ha hX D E hCone hz₁ hz₂ p.2
      (hRange p hp).1 (hRange p hp).2.1 (hRange p hp).2.2
  have hZ : EqOn Z₁ Z₂ S := fun p hp => Prod.ext rfl (coords p hp).1
  have hW₁ (p : ℝ × ℝ) (hp : p ∈ S) : w₁ (Z₁ p) = p := Prod.ext rfl (coords p hp).2.1
  have hW₂ (p : ℝ × ℝ) (hp : p ∈ S) : w₂ (Z₁ p) = p := by
    rw [hZ hp]
    exact Prod.ext rfl (coords p hp).2.2.1
  refine ⟨hZ, image_congr hZ, ?_, ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    simpa only [Function.comp_apply,hW₁ p hp,hW₂ p hp] using hr hp
  · rintro _ ⟨p,hp,rfl⟩
    simpa only [Function.comp_apply,hW₁ p hp,hW₂ p hp] using hφ hp
  · rintro _ ⟨p,hp,rfl⟩
    have hH : H₁ (i₁ (Z₁ p).2) = H₂ (i₂ (Z₁ p).2) := by
      conv_rhs => rw [hZ hp]
      exact (coords p hp).2.2.2
    dsimp only [L₁,L₂]
    have hExp : 1/(2*m) = b := firstStripPower_exponent ha
    rw [hW₁ p hp,hW₂ p hp,hΩ hp,hH,hExp,Real.exp_neg,← div_eq_mul_inv,div_div]

/-- The matching-time weight in the two side estimates is the same at
every negative physical outgoing label. -/
theorem rr64B2_matchingCurveWeight {c Λ eps v : ℝ}
    (hΛ : Λ < 0) (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) (hv : v < 0) :
    let d := cEps c eps
    let b := 1-d^2
    let K := (curveCoeffEps c Λ eps)^b
    (-(|negativePowerChart b v|/K)^(1/(2-alphaC d))) = inverseEpsilonCurve c Λ eps v := by
  intro d b K
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hK : 0 < K := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
  have hβ := (Riid288.curveC_exponents ha₀ ha₁).2.1
  obtain ⟨hs,hsv⟩ := rr64bW_inverseCurve hΛ hd hv
  apply strip2B_realFirstStripMatchingTime hK hβ hs
  exact (firstStripPower_matchingCurve hΛ hd (inverseEpsilonCurve c Λ eps v)).symm.trans
    (congrArg (negativePowerChart b) hsv)

end CriticalCollapse.Cond
