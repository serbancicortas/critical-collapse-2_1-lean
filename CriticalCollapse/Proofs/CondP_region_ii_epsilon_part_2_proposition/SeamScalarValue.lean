module

public import CriticalCollapse.Proofs.RrChainB.CurveScalarData
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem B0 B0x287 MiscBGB NCData RrChainB Rrx294

/-- Proposition 6.5 (L.2681, L.2730). At the terminal seam the
prescribed scalar differs from its central logarithm by a uniform constant.
RR-64-A identifies the terminal value with the clipped curve estimate. -/
theorem regionIIEpsilonPart2_terminalScalarValue {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ A > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb)
      (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)),
      let t := uEps ε
      let c := b0c n
      let s := epsilonSeam c Λ ε
      uIn ≤ t → t ≤ s → s < 0 →
      |(1-ε)*φb (toUV n (t,s)) + cEps c ε * Real.log (-t)| ≤ A := by
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) Λ 0)^(-4/7:ℝ)
  obtain ⟨C,hC,U,hU,e,he,H⟩ := rr64A_sourceCurveScalarData hn hΛ
  let U' := min (min U uA) (bgSourceCutoff hn hΛ)
  have hU' : 0 < U' := lt_min (lt_min hU (rr64A_sourceCurveCutoff hn hΛ).1) (bgSourceCutoff_pos hn hΛ)
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨U',hU',min e (1/16),lt_min he (by norm_num),C+2*Real.log 2,by positivity,?_⟩
  intro uIn hu V₀ hV Ωb rb φb hBg hCen ε hε t c s hut hts hs
  have hε16 : ε ≤ 1/16 := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨O,R,F,_,_,hTrace,hRows⟩ := H c (b0c_sq_eq n hn) uIn
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩ ε
    ⟨hε.1,hε.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have ht : t < 0 := uEps_neg hε.1
  obtain ⟨hp,hVal,_⟩ := hRows t ⟨hut,le_rfl⟩
  have hEq := (hTrace s hp).2
  have hBgEq := (Prio12.rr64A_standingBackgroundNegative hn hΛ
    ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩ hV hBg hCen (t,s)
    ⟨hut,hts,hs⟩).2.2
  let ce := cEps c ε
  let z := (1+Real.sqrt (|s|/|t|))/2
  change |F (t,s)-(-ce*Real.log |t|-2*ce*Real.log z)| ≤
    C*|t|^(2-ce^2*(ce^2+1)+(ce^2+1)/2) at hVal
  have h01 := (b0Par_c_sq_mem n hn).1
  have hce : ce^2 < 1 :=
    (rrP_parameterShifts h01.1 h01.2 hε.1.le hε16).2.2.2.2.1.trans_lt h01.2
  have habs : |ce| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hRatio : |s|/|t| ≤ 1 := by
    rw [div_le_one (abs_pos.mpr ht.ne),abs_of_neg hs,abs_of_neg ht]
    exact neg_le_neg hts
  have hRoot : Real.sqrt (|s|/|t|) ≤ 1 := by simpa using Real.sqrt_le_sqrt hRatio
  have hz : 1/2 ≤ z := by dsimp [z]; linarith only [Real.sqrt_nonneg (|s|/|t|)]
  have hz₁ : z ≤ 1 := by dsimp [z]; linarith only [hRoot]
  have hzpos : 0 < z := (by norm_num : (0:ℝ) < 1/2).trans_le hz
  have hloglo := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hz
  rw [one_div,Real.log_inv] at hloglo
  have hlogz : |Real.log z| ≤ Real.log 2 := by
    rw [abs_of_nonpos (Real.log_nonpos hzpos.le hz₁)]
    linarith only [hloglo]
  have hLogTerm : |2*ce*Real.log z| ≤ 2*Real.log 2 := by
    rw [abs_mul,abs_mul,abs_of_pos two_pos,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) habs).trans hlogz) (by norm_num)
  have hT : |t| ≤ 1 := by
    change |uEps ε| ≤ 1
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (one_div_nonneg.mpr hε.1.le))
  have hWeight := Real.rpow_le_one (abs_nonneg t) hT
    (show 0 ≤ 2-ce^2*(ce^2+1)+(ce^2+1)/2 by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hce.le) (show 0 ≤ ce^2+2 by positivity),sq_nonneg ce])
  have hNorm := hVal.trans (mul_le_of_le_one_right hC.le hWeight)
  change F (t,s) = (1-ε)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,s)) at hEq
  rw [show c/b0c n = 1 from div_self (b0Par_c_pos n hn).ne',one_mul,← hBgEq] at hEq
  rw [← hEq,← abs_of_neg ht]
  change abs (F (t,s)+ce*Real.log |t|) ≤ _
  calc
    _ = |(F (t,s)-(-ce*Real.log |t|-2*ce*Real.log z))-2*ce*Real.log z| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hNorm hLogTerm)

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_terminalScalarValue
