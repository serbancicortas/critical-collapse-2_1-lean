module

public import CriticalCollapse.Proofs.RrChainB.ChartInheritedRange
public import CriticalCollapse.Proofs.RrChainA.Anomaly
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set DoubleNull NCData Elem GammaCe Rrx294 RrChainB RrChainC RrChainA EpsChainB Ri211

/-- RR-F1-DOWNSTREAM §§0 and 3.4. Equality of the prescribed outgoing
radius values determines the logarithmic anomaly and its signed first
jet on the whole closed outgoing cone. -/
theorem rr64b1_coneAnomaly_congr {t b eps Λ : ℝ}
    (R₁ R₂ : NonCollapsingSolutionData t b eps Λ)
    (hEq : ∀ v ∈ Icc t b, R₁.radiusEps (t,v) = R₂.radiusEps (t,v)) :
    ∀ v ∈ Icc t b,
      eps*(2-eps)*Real.log (2*partialV R₁.domain R₁.radius (t,v)) =
        eps*(2-eps)*Real.log (2*partialV R₂.domain R₂.radius (t,v)) ∧
      eps*(2-eps)*(partialV R₁.domain (partialV R₁.domain R₁.radius) (t,v) /
        partialV R₁.domain R₁.radius (t,v)) =
      eps*(2-eps)*(partialV R₂.domain (partialV R₂.domain R₂.radius) (t,v) /
        partialV R₂.domain R₂.radius (t,v)) := by
  let H := fun (R : NonCollapsingSolutionData t b eps Λ) v =>
    eps*(2-eps)*Real.log (2*partialV R.domain R.radius (t,v))
  have hR : EqOn (H R₁) (H R₂) (Icc t b) := by
    intro v hv
    have d₁ := trace_hasDerivWithinAt R₁.cone
      (R₁.solution.2.2.2.1.differentiableOn (by norm_num) _ (R₁.cone v hv))
    have d₂ := trace_hasDerivWithinAt R₂.cone
      (R₂.solution.2.2.2.1.differentiableOn (by norm_num) _ (R₂.cone v hv))
    have htrace (x : ℝ) (hx : x ∈ Icc t b) : R₁.radius (t,x) = R₂.radius (t,x) :=
      (R₁.radius_data x hx).symm.trans ((hEq x hx).trans (R₂.radius_data x hx))
    have h := (uniqueDiffOn_Icc R₁.hab v hv).eq_deriv _ d₂ (d₁.congr_of_mem (fun x hx => (htrace x hx).symm) hv)
    exact congrArg (fun r : ℝ => eps*(2-eps)*Real.log (2*r)) h.symm
  intro v hv
  refine ⟨hR hv,?_⟩
  exact (uniqueDiffOn_Icc R₁.hab v hv).eq_deriv _ (rrF1H_firstDerivative R₂ hv)
    ((rrF1H_firstDerivative R₁ hv).congr_of_mem (fun x hx => (hR hx).symm) hv) |>.symm

/-- RR-F1-DOWNSTREAM (3.2) in the real power coordinate. The exact
derivative of the constant-extended prescribed anomaly equals the
signed first power anomaly throughout every closed chart interval. -/
theorem rr64b1_extendedAnomalyDerivative {t b eps Λ m A : ℝ}
    (R : NonCollapsingSolutionData t b eps Λ) (hm : 0 < m)
    (hb : b < 0) (hA : A < -|t|^(1/(2*m))) :
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let J := Icc A (P b)
    let v := outgoingPowerInverse m
    let H := fun x : ℝ => eps*(2-eps)*Real.log (2*partialV R.domain R.radius (t,x))
    let E := fun V => if P t < V then H (v V) else H (v (P t))
    ContDiffOn ℝ 1 E J →
    ∀ V ∈ J,
      derivWithin E J V = (2*m*(-V)^(2*m-1))*
        (if t < v V then eps*(2-eps)*
          (partialV R.domain (partialV R.domain R.radius) (t,v V) /
            partialV R.domain R.radius (t,v V)) else 0) := by
  intro P J v H E hE V hV
  have ht := R.hab.trans hb
  have htP : P t < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
  have hbP : P b < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hab : P t < P b := by
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg b)
      (by rw [abs_of_neg hb,abs_of_neg ht]; exact neg_lt_neg R.hab) (by positivity)
  have hVneg := hV.2.trans_lt hbP
  have hmono := (rrF1ChDef_powerInverseGeometry hm).2
  have hvt : v (P t) = t := rrF1ChDef_powerInverse_left hm ht
  have hvb : v (P b) = b := rrF1ChDef_powerInverse_left hm hb
  have hEd := hE.differentiableOn (by norm_num) V hV
  by_cases hRight : P t < V
  · have hV' : V ∈ Icc (P t) (P b) := ⟨hRight.le,hV.2⟩
    have hmap : MapsTo v (Icc (P t) (P b)) (Icc t b) := by
      intro W hW
      have hWneg := hW.2.trans_lt hbP
      exact ⟨hvt ▸ hmono.monotoneOn htP hWneg hW.1,
        hvb ▸ hmono.monotoneOn hWneg hbP hW.2⟩
    have hstrict : t < v V := hvt ▸ hmono htP hVneg hRight
    have hEq : EqOn E (H ∘ v) (Icc (P t) (P b)) := by
      intro W hW
      rcases hW.1.eq_or_lt with h | h
      · subst W
        simp [E]
      · simp [E,h]
    have hSame := derivWithin_subset (Icc_subset_Icc hA.le le_rfl)
      (uniqueDiffOn_Icc hab V hV') hEd
    rw [← hSame,derivWithin_congr hEq (hEq hV'),ite_eq_left hstrict]
    have hd := (rrF1H_firstDerivative R (hmap hV')).comp V
      (rrF1ChDef_powerInverseJets (m := m) hVneg).1.hasDerivWithinAt hmap
    rw [hd.derivWithin (uniqueDiffOn_Icc hab V hV')]
    ring
  · have hV' : V ∈ Icc A (P t) := ⟨hV.1,le_of_not_gt hRight⟩
    have hle : v V ≤ t := hvt ▸ hmono.monotoneOn hVneg htP hV'.2
    have hEq : EqOn E (fun _ => H (v (P t))) (Icc A (P t)) := by
      intro W hW
      simp [E,not_lt.mpr hW.2]
    have hSame := derivWithin_subset (Icc_subset_Icc le_rfl hab.le)
      (uniqueDiffOn_Icc hA V hV') hEd
    rw [← hSame,derivWithin_congr hEq (hEq hV'),derivWithin_fun_const,ite_eq_right (not_lt.mpr hle)]
    simp


/-- RR-F1-DOWNSTREAM §3.4 and RR-64-B §3.5. A single closed interval
contains the whole raw first strip and carries the normalized correction,
its signed power jet and the quantitative Jacobian and weight bounds. -/
theorem rr64b1_correctedChartOnStrip {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ c uIn eps : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      uIn ∈ Ico (-(rr63RegionICutoff hn hΛ)) 0 →
      eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) →
      ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      let t := uEps eps
      let b := epsilonSeam c Λ eps
      let α := (cEps c eps)^2
      let m := firstStripIndex c eps
      let V := firstStripPowerV c eps
      let v := outgoingPowerInverse m
      let H := fun x => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (t,x))
      let E := fun x => if V t < x then H (v x) else H (v (V t))
      let g := renormalizedV E (V b)
      let P := (fun q : ℝ × ℝ => (q.1,negativePowerChart (1-α) q.2)) ''
        firstStrip c Λ uIn eps
      ∃ A < V t,
        let J := Icc A (V b)
        V t < V b ∧ MapsTo Prod.snd P J ∧ ContDiffOn ℝ 1 E J ∧ g (V b) = V b ∧
        (∀ W ∈ J,
          (1/2 : ℝ) ≤ Real.exp (-E W) ∧ Real.exp (-E W) ≤ 2 ∧
          (1/2 : ℝ)*|W| ≤ |g W| ∧ |g W| ≤ 2*|W| ∧
          |derivWithin E J W| ≤ C*eps ∧
          derivWithin E J W = (2*m*|v W|^α)*
            (if t < v W then eps*(2-eps)*
              (partialV D.domain (partialV D.domain D.radius) (t,v W) /
                partialV D.domain D.radius (t,v W)) else 0)) := by
  obtain ⟨C,hC,HC⟩ := rrF1ChDef_inheritedRange hn hΛ
  refine ⟨C,hC,?_⟩
  intro c uIn eps hc hu he D hDom hCenter t b α m V v H E g P
  have hu' : uIn ∈ Ico (-(min (rr63RegionICutoff hn hΛ) (rr63RegionICutoff hn hΛ))) 0 := by
    simpa using hu
  have he' : eps ∈ Ioo (0:ℝ) (min (min (1/16:ℝ) (1/16)) (eps1 uIn)) := by
    simpa using he
  obtain ⟨hVtb,hVb,_,_,_,_,hEnd,_,_,_,HChart⟩ :=
    HC (rr63RegionICutoff hn hΛ) (1/16) c hc uIn hu' eps he' D hDom hCenter
  change V t < V b at hVtb
  change V b < 0 at hVb
  change g (V b) = V b at hEnd
  have ht := uEps_neg he.1
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hc0 hc1 he.1.le (he.2.le.trans (min_le_left _ _))
  have hα : α < 1 := hshift.2.2.2.2.1.trans_lt hc1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hshift.2.2.2.1])
  have hb0 : b < 0 := vCurveEps_neg c Λ eps _ hΛ hce ht
  have hm : 0 < m := by dsimp [m,firstStripIndex]; positivity
  have hScale : 1/(2*m) = 1-α := by
    dsimp [m,firstStripIndex,α]
    field_simp [(sub_pos.mpr hα).ne']
  have hPow (x : ℝ) (hx : x < 0) : V x = negativePowerChart (1-α) x := by
    change -|x|^(1/(2*m)) = -(-x)^(1-α)
    rw [hScale,abs_of_neg hx]
  let β := 2-alphaEps c eps
  let K := (curveCoeffEps c Λ eps)^(1-α)
  have hβ : 0 ≤ β := by
    change 0 ≤ 2-α*(α+1)
    have h := mul_nonneg (sub_nonneg.mpr hα.le) (show 0 ≤ α+2 by dsimp [α]; positivity)
    linarith only [show (1-α)*(α+2) = 2-α*(α+1) by ring,h]
  have hK : 0 ≤ K := Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg Λ) _)) _
  let A := min (-(K*|uIn|^β)) (V t)-1
  have hA : A < V t := by dsimp only [A]; linarith only [min_le_right (-(K*|uIn|^β)) (V t)]
  refine ⟨A,hA,?_⟩
  intro J
  have hJ : MapsTo Prod.snd P J := by
    rw [show P = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧
      -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|t|^β)} from
      firstStripPower_eq_realFirstStrip hΛ hce hα ht]
    intro q hq
    change uIn ≤ q.1 ∧ q.1 ≤ t ∧ -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|t|^β) at hq
    have hU : |q.1| ≤ |uIn| := by
      rw [abs_of_neg (hq.2.1.trans_lt ht),abs_of_neg hu.2]
      exact neg_le_neg hq.1
    have hLow : -(K*|uIn|^β) ≤ -(K*|q.1|^β) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hU hβ) hK)
    have hAb : A ≤ -(K*|uIn|^β) := by
      dsimp only [A]
      linarith only [min_le_left (-(K*|uIn|^β)) (V t)]
    refine ⟨hAb.trans (hLow.trans hq.2.2.1),?_⟩
    rw [hPow b hb0]
    exact (firstStripPower_matchingCurve hΛ hce t).symm ▸ hq.2.2.2
  obtain ⟨hE,_,_,HPoint,_,_⟩ := HChart A hA
  change ContDiffOn ℝ 1 E J at hE
  refine ⟨hVtb,hJ,hE,hEnd,?_⟩
  intro W hW
  obtain ⟨_,_,hLo,hHi,hWLo,hWHi,hD,_⟩ := HPoint W hW
  change (1/2 : ℝ) ≤ Real.exp (E W) at hLo
  change Real.exp (E W) ≤ 2 at hHi
  have hInv : (1/2 : ℝ) ≤ Real.exp (-E W) ∧ Real.exp (-E W) ≤ 2 := by
    rw [Real.exp_neg, ← one_div (Real.exp (E W))]
    exact ⟨(le_div_iff₀ (Real.exp_pos _)).2 (by linarith only [hHi]),
      (div_le_iff₀ (Real.exp_pos _)).2 (by linarith only [hLo])⟩
  refine ⟨hInv.1,hInv.2,hWLo,hWHi,hD,?_⟩
  have hDeriv := rr64b1_extendedAnomalyDerivative D hm hb0 hA hE W hW
  change derivWithin E J W = _ at hDeriv
  rw [hDeriv]
  have hW0 : W < 0 := hW.2.trans_lt hVb
  have hmα : (2*m)*α = 2*m-1 := by
    have hmrel := hScale
    have hden : 2*m ≠ 0 := by positivity
    field_simp [hden] at hmrel
    linarith only [hmrel]
  have hWeight : |v W|^α = (-W)^(2*m-1) := by
    change |-(-W)^(2*m)|^α = _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hW0.le) _),
      ← Real.rpow_mul (neg_nonneg.mpr hW0.le),hmα]
  rw [hWeight]

end CriticalCollapse.RrChainD
