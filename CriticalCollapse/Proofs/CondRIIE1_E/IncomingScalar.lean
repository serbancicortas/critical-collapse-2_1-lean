module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripCompleteMatchingData
public import CriticalCollapse.Proofs.EpsChainB.FirstStripScalarValue
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem EpsChainB NCData RrChainA RrChainB RrChainC Rrx294

set_option autoImplicit false

/-- The matching-curve data and the first-strip incoming derivative bound
give an order-zero scalar bound on the fixed incoming cone. The bound is
chosen before the background and the perturbation. -/
theorem riiE1E_incomingScalar {n : ℕ} {Λ C : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) (hC : 0 < C) :
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ico (-U) (0:ℝ), ∃ C_in > 0,
      ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ I Ω r φ →
      HasCenterData I (phiCenterLog d) Ω r φ →
      (∀ v, (t,v) ∈ I →
        r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
      ContDiffOn ℝ 1 φ S →
      (∀ p ∈ S, abs (partialU S φ p-d/|p.1|) ≤ C*|p.1|^(1-alphaC d)) →
      ∀ p ∈ S, p.1 = uIn → |φ p| ≤ C_in := by
  obtain ⟨Ca,hCa,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hMatch⟩ :=
    firstStrip_completeMatchingData hn hΛ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,UA,hUA,eA,heA,hMatch⟩ :=
    hMatch 1 ⟨zero_lt_one,le_rfl⟩
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps
    (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)
  have huA : 0 < uA := (rr64A_sourceCurveCutoff hn hΛ).1
  let U := min 1 (min UA uA)
  let e := min eA (1/16)
  let c := b0c n
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  let β := 2-alphaC c
  have hβ : 0 < β := by
    change 0 < 2-c^2*(c^2+1)
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  refine ⟨U,lt_min one_pos (lt_min hUA huA),e,lt_min heA (by norm_num),?_⟩
  intro uIn hu
  have huOne : -1 ≤ uIn := (neg_le_neg (min_le_left _ _)).trans hu.1
  have huMatch : uIn ∈ Ico (-(min UA uA)) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have huAbs : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [huOne]
  obtain ⟨_,_,hMatch⟩ := hMatch uIn huMatch
  let C_in := Ca+2*Real.log 2+C/β+|Real.log (-uIn)|
  have hC_in : 0 < C_in := by
    dsimp only [C_in]
    positivity
  refine ⟨C_in,hC_in,?_⟩
  intro V₀ hV₀ Ωb rb φb hBg hBgC eps hε _ t d I S Ω r φ hSolI hCentre hData hReg hFirst p hp hpu
  have hεA : eps ∈ Ioo (0:ℝ) (min eA (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have hε16 : eps ≤ 1/16 := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hShift := rrP_parameterShifts hc0 hc1 hε.1.le hε16
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hShift.2.2.2.1)
  have hd₂ : d^2 ≤ c^2 := hShift.2.2.2.2.1
  have hd₁ : d^2 < 1 := hd₂.trans_lt hc1
  have hβd : β ≤ 2-alphaC d := by
    change 2-c^2*(c^2+1) ≤ 2-d^2*(d^2+1)
    have hAdd : d^2+1 ≤ c^2+1 := by linarith only [hd₂]
    have hprod := mul_le_mul hd₂ hAdd
      (by positivity : 0 ≤ d^2+1) (sq_nonneg c)
    linarith only [hprod]
  have hβd₀ := hβ.trans_le hβd
  obtain ⟨curve,_,_,_,_,_,_,_,hCurveAgree,hCurveLow,_,_,_,_⟩ := hMatch eps hεA
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hBg).1
  have hCurvePhi := (hCurveAgree (paperLapse n Ωb) (fun p => rb (toUV n p))
    (fun p => φb (toUV n p)) Ω r φ hPaper hBgC hSolI hCentre
    (fun v hv => hData v ⟨(hp.1.1.trans hp.1.2.1),le_rfl,hv.1,hv.2⟩)).2.2.2.2.2.2
  have hCurve (u : ℝ) (hu' : u ∈ Icc uIn t) :
      u ≤ vCurveEps c Λ eps u ∧
      |φ (u,vCurveEps c Λ eps u)-(-d*Real.log (-u)-2*d*
        Real.log (1/2*(1+Real.sqrt (vCurveEps c Λ eps u/u))))| ≤
        Ca*|u|^(2-alphaC d+alphaC d/(2*d^2)) := by
    obtain ⟨hq,hVal,_⟩ := hCurveLow.1 u hu'
    have huNeg := hu'.2.trans_lt (uEps_neg hε.1)
    have hvNeg := vCurveEps_neg c Λ eps u hΛ hd huNeg
    have hExp : alphaC d/(2*d^2) = (d^2+1)/2 := by
      change d^2*(d^2+1)/(2*d^2) = (d^2+1)/2
      field_simp [hd]
    have hRatio : |vCurveEps c Λ eps u|/|u| = vCurveEps c Λ eps u/u := by
      rw [abs_of_neg hvNeg,abs_of_neg huNeg,neg_div,div_neg,neg_neg]
    change |curve.phiEps (u,vCurveEps c Λ eps u)-
      (-d*Real.log |u|-2*d*Real.log ((1+Real.sqrt (|vCurveEps c Λ eps u|/|u|))/2))| ≤
        Ca*|u|^(2-alphaC d+(d^2+1)/2) at hVal
    rw [hRatio,abs_of_neg huNeg] at hVal
    refine ⟨hq.2.2.1,?_⟩
    rw [← hCurvePhi hq,hExp]
    simpa only [abs_of_neg huNeg,div_eq_mul_inv,one_mul,mul_comm ((2:ℝ)⁻¹)] using hVal
  have hVal := firstStrip_scalarValueFromCurveData hΛ hε.1 hd hd₁ huOne
    hC.le hCa.le hReg hFirst hCurve p hp
  rw [hpu] at hVal
  have hRpow := Real.rpow_le_one (abs_nonneg uIn) huAbs hβd₀.le
  have hRatio := div_le_div_of_nonneg_left hC.le hβ hβd
  have hdAbs : |d| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
    exact hd₁.le
  have hLog : |d*Real.log (-uIn)| ≤ |Real.log (-uIn)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hdAbs
  calc
    |φ p| = |(φ p+d*Real.log (-uIn))-d*Real.log (-uIn)| := by rw [add_sub_cancel_right]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hVal hLog)
    _ ≤ C_in := by
      have hProduct := (mul_le_of_le_one_right
        (div_nonneg hC.le hβd₀.le) hRpow).trans hRatio
      dsimp only [C_in]
      linarith only [hProduct]

end CriticalCollapse.Cond
