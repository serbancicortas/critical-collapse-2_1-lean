module

public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.Rrx294.SmallCutoff
public import CriticalCollapse.Proofs.SmallB151.RegionIICurves

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.4, 2.7–2.8).
The horizontal and vertical integrations over the closed matching-curve
triangle describe the same bulk integral. The inverse-curve condition
specifies its two slice representations. Continuity on the triangle
suffices, including when the past of the evaluation point degenerates. -/
theorem rr64c1_matchingTriangleSwap {u uEnd VStart V : ℝ}
    {uCurve VCurve : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hu : u ≤ uEnd) (hV : VStart ≤ V)
    (hUV : ∀ y ∈ Icc VStart V, uCurve y ∈ Icc u uEnd)
    (hVU : ∀ x ∈ Icc u uEnd, VCurve x ∈ Icc VStart V)
    (hInv : ∀ x ∈ Icc u uEnd, ∀ y ∈ Icc VStart V,
      VCurve x ≤ y ↔ x ≤ uCurve y)
    (hc : Continuous VCurve)
    (hf : ContinuousOn f ((Icc u uEnd ×ˢ Icc VStart V) ∩ {p | VCurve p.1 ≤ p.2})) :
    (∫ x in u..uEnd, ∫ y in VCurve x..V, f (x,y)) =
      ∫ y in VStart..V, ∫ x in u..uCurve y, f (x,y) := by
  let D : Set (ℝ × ℝ) := (Icc u uEnd ×ˢ Icc VStart V) ∩ {p | VCurve p.1 ≤ p.2}
  let F := D.indicator f
  have hD : IsCompact D :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (hc.comp continuous_fst) continuous_snd)
  have hF : Integrable F :=
    (integrable_indicator_iff hD.measurableSet).2 (hf.integrableOn_compact hD)
  have hX : ∀ x ∈ Icc u uEnd, (∫ y in VStart..V, F (x,y)) =
      ∫ y in VCurve x..V, f (x,y) := by
    intro x hx
    rw [intervalIntegral.integral_of_le hV, intervalIntegral.integral_of_le (hVU x hx).2,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ y in Icc VStart V, (Icc (VCurve x) V).indicator (fun y => f (x,y)) y := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        have hMem : (x,y) ∈ D ↔ y ∈ Icc (VCurve x) V := by
          exact ⟨fun h => ⟨h.2,hy.2⟩, fun h => ⟨⟨hx,hy⟩,h.1⟩⟩
        change F (x,y) = _
        by_cases hm : y ∈ Icc (VCurve x) V
        · rw [indicator_of_mem hm, show F (x,y) = f (x,y) from indicator_of_mem (hMem.mpr hm) f]
        · rw [indicator_of_notMem hm,
            show F (x,y) = 0 from indicator_of_notMem (mt hMem.mp hm) f]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Icc,
          inter_eq_right.mpr (Icc_subset_Icc_left (hVU x hx).1)]
  have hY : ∀ y ∈ Icc VStart V, (∫ x in u..uEnd, F (x,y)) =
      ∫ x in u..uCurve y, f (x,y) := by
    intro y hy
    rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le (hUV y hy).1,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    calc
      _ = ∫ x in Icc u uEnd, (Icc u (uCurve y)).indicator (fun x => f (x,y)) x := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        have hMem : (x,y) ∈ D ↔ x ∈ Icc u (uCurve y) := by
          exact ⟨fun h => ⟨hx.1,(hInv x hx y hy).mp h.2⟩,
            fun h => ⟨⟨hx,hy⟩,(hInv x hx y hy).mpr h.2⟩⟩
        change F (x,y) = _
        by_cases hm : x ∈ Icc u (uCurve y)
        · rw [indicator_of_mem hm, show F (x,y) = f (x,y) from indicator_of_mem (hMem.mpr hm) f]
        · rw [indicator_of_notMem hm,
            show F (x,y) = 0 from indicator_of_notMem (mt hMem.mp hm) f]
      _ = _ := by
        rw [setIntegral_indicator measurableSet_Icc,
          inter_eq_right.mpr (Icc_subset_Icc_right (hUV y hy).2)]
  calc
    _ = ∫ x in u..uEnd, ∫ y in VStart..V, F (x,y) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hu]
      exact fun x hx => (hX x hx).symm
    _ = ∫ y in VStart..V, ∫ x in u..uEnd, F (x,y) :=
      intervalIntegral_intervalIntegral_swap hF.integrableOn
    _ = _ := by
      apply intervalIntegral.integral_congr
      rwa [uIcc_of_le hV]

private theorem prescribedMatchingCurveFormula {n : ℕ} {c Λ eps : ℝ}
    (hΛ : Λ < 0) (hc : NCData.cEps c eps ≠ 0) :
    let K := NCData.curveCoeffEps c Λ eps
    let beta := ((NCData.cEps c eps)^2+2)/(2*(n : ℝ))
    (fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))) =
      fun x => -(K^(1/(2*(n : ℝ)))*|x|^beta) := by
  intro K beta
  have hK : 0 < K := mul_pos
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  funext x
  have hAlpha : NCData.alphaEps c eps / (NCData.cEps c eps)^2 =
      (NCData.cEps c eps)^2+1 := by unfold NCData.alphaEps; field_simp
  have hCurve : NCData.vCurveEps c Λ eps x = -(K*|x|^((NCData.cEps c eps)^2+2)) := by
    unfold NCData.vCurveEps
    rw [hAlpha]
    dsimp [K, NCData.curveCoeffEps]
    ring
  rw [hCurve,abs_neg,abs_of_nonneg (by positivity),Real.mul_rpow hK.le (by positivity),
    ← Real.rpow_mul (abs_nonneg x)]
  congr 2
  dsimp [beta]
  ring

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4).
In the background outgoing chart, the prescribed epsilon matching curve
has a unique inverse on the whole negative integration interval. The
two energy bulk integrals therefore use the same actual source triangle. -/
theorem rr64c1_prescribedTriangleSwap {n : ℕ} (hn : 1 ≤ n)
    {c Λ eps u uEnd : ℝ} (hΛ : Λ < 0) (hc : NCData.cEps c eps ≠ 0)
    (hu : u ≤ uEnd) (hEnd : uEnd < 0) {f : ℝ × ℝ → ℝ} :
    let chart := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
    let inverse := Function.invFunOn chart (Icc u uEnd)
    ContinuousOn f ((Icc u uEnd ×ˢ Icc (chart u) (chart uEnd)) ∩ {p | chart p.1 ≤ p.2}) →
    (∫ x in u..uEnd, ∫ y in chart x..chart uEnd, f (x,y)) =
      ∫ y in chart u..chart uEnd, ∫ x in u..inverse y, f (x,y) := by
  intro chart inverse hf
  let K := NCData.curveCoeffEps c Λ eps
  let beta := ((NCData.cEps c eps)^2+2)/(2*(n : ℝ))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 0 < K := mul_pos
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hBeta : 0 < beta := by dsimp [beta]; positivity
  have hFormula : chart = fun x => -(K^(1/(2*(n : ℝ)))*|x|^beta) :=
    prescribedMatchingCurveFormula (n := n) hΛ hc
  have hMono : StrictMonoOn chart (Icc u uEnd) := by
    rw [hFormula]
    exact (SmallB151.strictMonoOn_negPow (Real.rpow_pos_of_pos hK _) hBeta).mono
      (fun x hx => hx.2.trans hEnd.le)
  have hCont : Continuous chart := hFormula ▸ SmallB151.continuous_negPow hBeta.le
  have hImage := hCont.continuousOn.image_Icc_of_monotoneOn hu hMono.monotoneOn
  have hDomain : ∀ y ∈ Icc (chart u) (chart uEnd), inverse y ∈ Icc u uEnd := by
    intro y hy
    have hy' : y ∈ chart '' Icc u uEnd := hImage.symm ▸ hy
    exact Function.invFunOn_mem hy'
  apply rr64c1_matchingTriangleSwap hu
    (hMono.monotoneOn (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu)
    hDomain (fun x hx => ⟨hMono.monotoneOn (left_mem_Icc.mpr hu) hx hx.1,
      hMono.monotoneOn hx (right_mem_Icc.mpr hu) hx.2⟩) _ hCont hf
  intro x hx y hy
  have hy' : y ∈ chart '' Icc u uEnd := hImage.symm ▸ hy
  have hInv : chart (inverse y) = y := Function.invFunOn_eq hy'
  calc
    chart x ≤ y ↔ chart x ≤ chart (inverse y) := by rw [hInv]
    _ ↔ x ≤ inverse y := hMono.le_iff_le hx (hDomain y hy)

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2, 2.6–2.8).
On every admissible incoming slice of the prescribed matching curve,
the background outgoing coordinate is comparable to the unperturbed
power. The coefficients precede the cone and epsilon. -/
theorem rr64c1_prescribedCurveWidth {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ Klo > 0, ∃ Khi > 0, ∀ {c eps u : ℝ},
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ 1/16 → u ∈ Icc (-1) (Elem.uEps eps) →
      let W := |NCData.vCurveEps c Λ eps u|^(1/(2*(n : ℝ)))
      let beta := (c^2+2)/(2*(n : ℝ))
      Klo*|u|^beta ≤ W ∧ W ≤ Khi*|u|^beta := by
  obtain ⟨L,hL,H,hH,hCoefficients⟩ := Rrx294.rrP_uniformCurveCoefficient hn hΛ
  let q := 1/(2*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨L^q,by positivity,2*H^q,by positivity,?_⟩
  intro c eps u hc he he16 hu W beta
  have hc1 : c^2 ≤ 1 := by rw [hc]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have hc0 : c ≠ 0 := by
    intro h
    rw [h,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hc
    have hh : 0 < (2*(n : ℝ)-1)/(2*(n : ℝ)) := div_pos (by linarith) (by positivity)
    linarith
  have hce : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith) hc0
  have hU : 0 < |u| := abs_pos.mpr (hu.2.trans_lt (Elem.uEps_neg he)).ne
  have hU1 : |u| ≤ 1 := by rw [abs_of_neg (hu.2.trans_lt (Elem.uEps_neg he))]; linarith [hu.1]
  have hCut : |Elem.uEps eps| ≤ |u| := by
    rw [abs_of_neg (hu.2.trans_lt (Elem.uEps_neg he)),abs_of_neg (Elem.uEps_neg he)]
    exact neg_le_neg hu.2
  have hWidth := Rrx294.rrP_powerWidth he hCut hU1
  let z := c^2*(eps-2)/(2*(n : ℝ))
  have hz : |z| ≤ 1 := by
    dsimp [z]
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg c),
      abs_of_neg (show eps-2 < 0 by linarith), abs_of_pos (show 0 < 2*(n : ℝ) by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ -(eps-2) by linarith)
    linarith
  have hExponent : ((NCData.cEps c eps)^2+2)/(2*(n : ℝ)) = beta+z*eps := by
    dsimp [beta,z,NCData.cEps]
    ring
  have hzNonpos : z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
      (by positivity)
  have hW : W = (NCData.curveCoeffEps c Λ eps)^q*|u|^(beta+z*eps) := by
    have hh := congrFun (prescribedMatchingCurveFormula (n := n) hΛ hce) u
    change -W = -((NCData.curveCoeffEps c Λ eps)^q*
      |u|^(((NCData.cEps c eps)^2+2)/(2*(n : ℝ)))) at hh
    rw [hExponent] at hh
    exact neg_injective hh
  obtain ⟨hLo,hHi⟩ := hCoefficients c eps hc he.le he16
  have hLoQ := Real.rpow_le_rpow hL.le hLo hq.le
  have hHiQ := Real.rpow_le_rpow (hL.le.trans hLo) hHi hq.le
  constructor
  · rw [hW]
    exact mul_le_mul hLoQ
      (Real.rpow_le_rpow_of_exponent_ge hU hU1
        (by linarith [mul_nonpos_of_nonpos_of_nonneg hzNonpos he.le]))
      (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg (hL.le.trans hLo) _)
  · have hFactor : |u|^(z*eps) ≤ 2 :=
      (hWidth z).2.trans (by simpa using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hz)
    rw [hW,Real.rpow_add hU]
    calc
      _ ≤ H^q*(|u|^beta*2) :=
        mul_le_mul hHiQ (mul_le_mul_of_nonneg_left hFactor (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring

end CriticalCollapse.RrChainE
