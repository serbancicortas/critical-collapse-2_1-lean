module

public import CriticalCollapse.Proofs.RrChainC.MatchingConeCarrier
public import CriticalCollapse.Proofs.RrChainC.MatchingConeChartAgreement
public import CriticalCollapse.Proofs.RrChainB.ChartInheritedRange

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Elem NCData GammaCe Ri211 Ria279 Rrx294 RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM §3.4, T2 and (3.2)).
The RR-F1-CH-DEF chart estimates hold on smooth outgoing subintervals
of the actual chart of the wider RR-64-A background. Restricting the
background to apply the chart supplier preserves this chart. -/
theorem rrF1T2_matchingCurveChartFibre {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-(min (rr63RegionICutoff hn hΛ)
      (min 1 (((2:ℝ)^(33/20:ℝ)*curveCoeffEps
        (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ))))) 0,
    ∀ eps ∈ Ioo (0:ℝ) (min
      (min (1/16) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))) (eps1 uIn)),
    ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
    D.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn →
    HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
    let a := uEps eps
    let b := epsilonSeam c Λ eps
    let m := firstStripIndex c eps
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let v := outgoingPowerInverse m
    let H := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
    let E := fun t => if P a < t then H (v t) else H (v (P a))
    let F := renormalizedV E (P b)
    ∀ l r : ℝ, l < r → r ≤ P b → (r ≤ P a ∨ P a ≤ l) →
    let J := Icc l r
    ContDiffOn ℝ 2 E J ∧
    ∀ V ∈ J,
      HasDerivWithinAt F (Real.exp (E V)) J V ∧
      |E V| ≤ Real.log 2 ∧
      |derivWithin E J V| ≤ C*eps ∧
      |iteratedDerivWithin 2 E J V| ≤ C*eps/|V| := by
  obtain ⟨C,hC,HC⟩ := rrF1ChDef_inheritedRange hn hΛ
  refine ⟨C,hC,?_⟩
  intro c hc uIn hu eps he D hD hCenter a b m P v H E F l r hlr hr hSide J
  let U₀ := min 1 (((2:ℝ)^(33/20:ℝ)*curveCoeffEps
    (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ))
  let e₀ := min (1/16 : ℝ) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))
  have hu₀ : uIn ∈ Ico (-U₀) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have he₀ : eps ∈ Ioc 0 e₀ := ⟨he.1,(he.2.trans_le (min_le_left _ _)).le⟩
  have heIn : eps < eps1 uIn := he.2.trans_le (min_le_right _ _)
  have he16 : eps ≤ 1/16 := he₀.2.trans (min_le_left _ _)
  have heChart : eps ∈ Ioo 0 (min (min (1/16:ℝ) e₀) (eps1 uIn)) :=
    ⟨he.1,lt_min (lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_left _ _))) heIn⟩
  obtain ⟨D',hD',_,_,_,_,_,_,_,hCenter',hSame⟩ :=
    rrF1T2_matchingConeCarrier hn hΛ hc hu₀ he₀ heIn D hD hCenter
  obtain ⟨hPab,hPb,_,_,hRight,hRightBounds,_,_,_,_,HChart⟩ :=
    HC U₀ e₀ c hc uIn hu eps heChart D' hD' hCenter'
  let H' := fun t => eps*(2-eps)*Real.log (2*partialV D'.domain D'.radius (a,t))
  let E' := fun t => if P a < t then H' (v t) else H' (v (P a))
  let F' := renormalizedV E' (P b)
  let A := min l (P a)-1
  have hA : A < P a := by dsimp only [A]; linarith only [min_le_right l (P a)]
  have hAl : A ≤ l := by dsimp only [A]; linarith only [min_le_left l (P a)]
  obtain ⟨hEwide,_,_,hWider,_,_⟩ := HChart A hA
  have ha := uEps_neg he.1
  have hb : b < 0 := by
    have hParms := RrChainA.rrP_sourceParameterBounds hn hc
    have hx := (rrP_parameterShifts hParms.1 hParms.2 he.1.le he16).2.2.2.1
    exact vCurveEps_neg c Λ eps _ hΛ (sq_pos_iff.mp (by linarith only [hx])) ha
  have hm : 0 < m := by
    have hParms := RrChainA.rrP_sourceParameterBounds hn hc
    have hx := (rrP_parameterShifts hParms.1 hParms.2 he.1.le he16).2.2.2.2.1.trans_lt hParms.2
    exact div_pos one_pos (by linarith only [hx])
  obtain ⟨hSameE,_,_⟩ := rrF1T2_matchingConeChartAgreement D D' hb hm hSame.symm
  have hClip (f : ℝ → ℝ) (t : ℝ) :
      (if P a < t then f (v t) else f (v (P a))) = f (v (max (P a) t)) := by
    by_cases ht : P a < t
    · simp only [ht,ite_true,max_eq_right ht.le]
    · simp only [ht,ite_false,max_eq_left (le_of_not_gt ht)]
  have hEE : EqOn E E' (Iic (P b)) := by
    intro t ht
    dsimp only [E,E']
    rw [hClip,hClip]
    exact hSameE ht
  have hFF : EqOn F F' (Iic (P b)) := by
    intro t ht
    change renormalizedV E (P b) t = renormalizedV E' (P b) t
    unfold renormalizedV
    congr 1
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_ge (show t ≤ P b from ht)] at hy
    change Real.exp (E y) = Real.exp (E' y)
    rw [hEE (show y ∈ Iic (P b) from hy.2)]
  have hSub : J ⊆ Icc A (P b) := Icc_subset_Icc hAl hr
  have hJb : J ⊆ Iic (P b) := fun _ ht => (hSub ht).2
  have hUnique : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hlr
  have hE' : ContDiffOn ℝ 1 E' (Icc A (P b)) := hEwide
  have hLeft : r ≤ P a → EqOn E' (fun _ => H' (v (P a))) J := by
    intro hl t ht
    exact ite_eq_right (not_lt_of_ge (ht.2.trans hl))
  have hE'₂ : ContDiffOn ℝ 2 E' J := by
    rcases hSide with hs | hs
    · exact contDiffOn_const.congr (hLeft hs)
    · exact (hRight.of_le (by norm_num)).mono (Icc_subset_Icc hs hr)
  refine ⟨hE'₂.congr (hEE.mono hJb),?_⟩
  intro V hV
  have hWideV := hWider V (hSub hV)
  have hDeriv : HasDerivWithinAt F' (Real.exp (E' V)) J V := hWideV.2.1.mono hSub
  have hEeq := hEE (hJb hV)
  have hFderiv : HasDerivWithinAt F (Real.exp (E V)) J V := by
    rw [hEeq]
    exact hDeriv.congr (fun t ht => hFF (hJb ht)) (hFF (hJb hV))
  have hHeight : |E V| ≤ Real.log 2 := by
    rw [hEeq,abs_le]
    have hlo : (1/2 : ℝ) ≤ Real.exp (E' V) := hWideV.2.2.1
    have hhi : Real.exp (E' V) ≤ 2 := hWideV.2.2.2.1
    refine ⟨?_,?_⟩
    · apply Real.exp_le_exp.mp
      simpa only [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div] using hlo
    · apply Real.exp_le_exp.mp
      simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using hhi
  have hFirst : |derivWithin E J V| ≤ C*eps := by
    rw [derivWithin_congr (hEE.mono hJb) hEeq,
      derivWithin_subset hSub (hUnique V hV) (hE'.differentiableOn (by norm_num) V (hSub hV))]
    exact hWideV.2.2.2.2.2.2.1
  have hV0 : V < 0 := (hJb hV).trans_lt hPb
  refine ⟨hFderiv,hHeight,hFirst,?_⟩
  rw [iteratedDerivWithin_congr (hEE.mono hJb) hV]
  rcases hSide with hs | hs
  · rw [iteratedDerivWithin_congr (hLeft hs) hV]
    simp only [iteratedDerivWithin_const,Nat.reduceEqDiff,ite_false,abs_zero]
    exact div_nonneg (mul_nonneg hC.le he.1.le) (abs_nonneg V)
  · let K := Icc (P a) (P b)
    have hJK : J ⊆ K := Icc_subset_Icc hs hr
    have hR : ContDiffOn ℝ 3 E' K := hRight
    have hEq : iteratedDerivWithin 2 E' J V = iteratedDerivWithin 2 E' K V := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hJK hUnique (uniqueDiffOn_Icc hPab)
        (hR.of_le (by norm_num)) hV]
    rw [hEq,le_div_iff₀ (abs_pos.mpr hV0.ne),mul_comm]
    exact (hRightBounds V (hJK hV)).2.2

end CriticalCollapse.RrChainC
