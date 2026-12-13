module

public import CriticalCollapse.Proofs.RiiOwnerB.IncomingAsymptotic
public import CriticalCollapse.Proofs.RrChainD.PowerIntegrals
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set MeasureTheory
/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3, error (b).
The radius and incoming scalar estimates give the quantitative error
in the coefficient of the weighted third scalar transport. -/
theorem firstStrip_thirdLapseScalarCoefficient {X r φu c a α Cr Cp : ℝ}
    (hX : 0 < X) (hX₁ : X ≤ 1) (hExp : 1 ≤ a+α) (hc : |c| ≤ 1)
    (hCr : 0 ≤ Cr) (hCp : 0 ≤ Cp)
    (hr : X/4 ≤ r) (hrErr : |r-X/2| ≤ Cr*X^(a+2))
    (hφ : |φu-c/X| ≤ Cp*X^(1-α)) :
    |φu/Real.sqrt r-c*Real.sqrt 2*X^(-(3/2):ℝ)| ≤ (2*Cp+4*Cr)*X^(1/2-α) := by
  let S := Real.sqrt r
  let T := Real.sqrt (X/2)
  have hS : 0 < S := Real.sqrt_pos.mpr ((by positivity : 0 < X/4).trans_le hr)
  have hT : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hx4 : X/4 ≤ X/2 := by linarith only [hX]
  have hST : X/4 ≤ S*T := by
    have hlow (z : ℝ) (hz : X/4 ≤ z) : Real.sqrt X/2 ≤ Real.sqrt z := by
      have H := Real.sqrt_le_sqrt hz
      rwa [Real.sqrt_div hX.le, show Real.sqrt (4:ℝ)=2 by norm_num] at H
    have H := mul_le_mul (hlow r hr) (hlow (X/2) hx4) (by positivity) hS.le
    change Real.sqrt X/2*(Real.sqrt X/2) ≤ S*T at H
    nlinarith only [H,Real.sq_sqrt hX.le]
  have hSTdiff : |S-T| ≤ Cr*X^(a+3/2) := by
    have H := RiiOwnerB.radius_sqrt_difference (q := a) (C := Cr/2) hX hr hx4
      (by positivity) (by linarith only [hrErr])
    linarith only [H]
  have hInvS : S⁻¹ ≤ 2*X^(-(1/2):ℝ) := by
    have H := RiiOwnerB.inverse_sqrt_radius_le hX hr
    change 1/(2*S) ≤ _ at H
    rw [show S⁻¹ = 2*(1/(2*S)) by ring]
    linarith only [H]
  have hInvDiff : |S⁻¹-T⁻¹| ≤ 4*Cr*X^(a+1/2) := by
    rw [show S⁻¹-T⁻¹=(T-S)/(S*T) by field_simp, abs_div,
      abs_of_pos (mul_pos hS hT),abs_sub_comm T S]
    calc
      _ ≤ (Cr*X^(a+3/2))/(X/4) :=
        (div_le_div_of_nonneg_right hSTdiff (mul_pos hS hT).le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hST)
      _ = 4*Cr*X^(a+1/2) := by
        rw [div_eq_mul_inv, show (X/4)⁻¹=4*X⁻¹ by ring, ← Real.rpow_neg_one]
        calc
          _ = 4*Cr*(X^(a+3/2)*X^(-1:ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hX]; congr 2; ring
  have hLead : (c/X)*T⁻¹=c*Real.sqrt 2*X^(-(3/2):ℝ) := by
    dsimp [T]
    rw [Real.sqrt_div hX.le,inv_div,Real.sqrt_eq_rpow X]
    calc
      _ = c*Real.sqrt 2*(X^(-1:ℝ)*X^(-(1/2):ℝ)) := by
        rw [Real.rpow_neg_one,Real.rpow_neg hX.le]
        ring
      _ = _ := by rw [← Real.rpow_add hX]; congr 2; ring
  have hErrU : |(φu-c/X)*S⁻¹| ≤ 2*Cp*X^(1/2-α) := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hS)]
    calc
      _ ≤ (Cp*X^(1-α))*(2*X^(-(1/2):ℝ)) := by gcongr
      _ = 2*Cp*(X^(1-α)*X^(-(1/2):ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hX]; congr 2; ring
  have hErrR : |(c/X)*(S⁻¹-T⁻¹)| ≤ 4*Cr*X^(1/2-α) := by
    have hcu : |c/X| ≤ X^(-1:ℝ) := by
      rw [abs_div,abs_of_pos hX,Real.rpow_neg_one,← one_div]
      exact div_le_div_of_nonneg_right hc hX.le
    rw [abs_mul]
    calc
      _ ≤ X^(-1:ℝ)*(4*Cr*X^(a+1/2)) := by gcongr
      _ = 4*Cr*(X^(-1:ℝ)*X^(a+1/2)) := by ring
      _ = 4*Cr*X^(a-1/2) := by rw [← Real.rpow_add hX]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hX hX₁ (by linarith only [hExp])) (by positivity)
  rw [← hLead,show φu/Real.sqrt r-(c/X)*T⁻¹ =
    (φu-c/X)*S⁻¹+(c/X)*(S⁻¹-T⁻¹) by change φu/S-_=_; ring]
  exact (abs_add_le _ _).trans ((add_le_add hErrU hErrR).trans_eq (by ring))

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3, error (b). Integrating the
coefficient error against the constant weighted matching scalar jet
uses the strictly negative primitive exponent and the curve power. -/
theorem firstStrip_thirdLapseCoefficientIntegral {u b W m α K C A D : ℝ} {f : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hW : 0 < W)
    (hα : (13/8:ℝ) ≤ α) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hCurve : |b|^(2-α) ≤ K*W)
    (hf : IntervalIntegrable f volume u b)
    (hErr : ∀ t ∈ Icc u b, |f t| ≤ C*|t|^(1/2-α))
    (hA : |A| ≤ D*W^(m-3)) :
    |∫ t in u..b, A*f t| ≤ 8*C*D*K*W^(m-2)*|b|^(-(1/2):ℝ) := by
  have hT : 0 < |b| := abs_pos.mpr hb.ne
  have hPower := RrChainD.strip2_powerIntegrable hub hb (1/2-α)
  have hF : |∫ t in u..b, f t| ≤ 8*C*|b|^(3/2-α) := by
    have hI := RrChainD.strip2_powerIntegralLowerScale hub hb
      (p := 1/2-α) (by linarith only [hα])
    have hBound : |b|^((1/2-α)+1)/(-((1/2-α)+1)) ≤ 8*|b|^(3/2-α) := by
      rw [show (1/2-α)+1=3/2-α by ring]
      apply (div_le_iff₀ (show 0 < -(3/2-α) by linarith only [hα])).mpr
      have h₈ : 1 ≤ 8*(-(3/2-α)) := by linarith only [hα]
      nlinarith only [mul_le_mul_of_nonneg_left h₈ (Real.rpow_nonneg hT.le (3/2-α))]
    calc
      _ ≤ ∫ t in u..b, |f t| := intervalIntegral.abs_integral_le_integral_abs hub
      _ ≤ ∫ t in u..b, C*|t|^(1/2-α) :=
        intervalIntegral.integral_mono_on hub hf.abs (hPower.const_mul C) hErr
      _ = C*(∫ t in u..b, |t|^(1/2-α)) := intervalIntegral.integral_const_mul C _
      _ ≤ C*(8*|b|^(3/2-α)) := mul_le_mul_of_nonneg_left (hI.trans hBound) hC
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul, abs_mul]
  calc
    _ ≤ (D*W^(m-3))*(8*C*|b|^(3/2-α)) := by gcongr
    _ = (8*C*D*W^(m-3)*|b|^(-(1/2):ℝ))*|b|^(2-α) := by
      calc
        _ = (8*C*D*W^(m-3))*|b|^(3/2-α) := by ring
        _ = _ := by
          have ht : |b|^(-(1/2):ℝ)*|b|^(2-α) = |b|^(3/2-α) := by
            rw [← Real.rpow_add hT]
            congr 1
            ring
          rw [mul_assoc (8*C*D*W^(m-3)), ht]
    _ ≤ (8*C*D*W^(m-3)*|b|^(-(1/2):ℝ))*(K*W) :=
      mul_le_mul_of_nonneg_left hCurve (by positivity)
    _ = _ := by
      calc
        _ = (8*C*D*K*|b|^(-(1/2):ℝ))*(W^(m-3)*W) := by ring
        _ = _ := by
          have hw : W^(m-3)*W = W^(m-2) := calc
            _ = W^(m-3)*W^(1:ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hW,show m-3+1=m-2 by ring]
          rw [hw]
          ring

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3, errors (a) and (a′).
Integrate the weighted third-scalar oscillation against the full
incoming coefficient. The matching-curve power controls the term
whose primitive is singular at the matching time. -/
theorem firstStrip_thirdLapseScalarErrorIntegral {u b W m a C K : ℝ} {F : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hu₁ : |u| ≤ 1) (hW : 0 < W)
    (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hCurve : W^(m-1) ≤ K*|b|) (hF : IntervalIntegrable F volume u b)
    (hErr : ∀ t ∈ Icc u b, |F t| ≤ C*|t|^(-(3/2):ℝ)*
      (|t|^(3*a+7/2)+W^(2*m-3)*|b|^(-1:ℝ)+W^(m-2)*|b|^(-(1/2):ℝ)*|t|^(a+3/2))) :
    |∫ t in u..b, F t| ≤ C*(|u|^(3*a+3)+(1+2*K)*W^(m-2)*|b|^(-(1/2):ℝ)) := by
  let B := W^(2*m-3)*|b|^(-1:ℝ)
  let D := W^(m-2)*|b|^(-(1/2):ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB' : B*|b|^(-(1/2):ℝ) ≤ K*D := by
    have hb₀ := abs_pos.mpr hb.ne
    have hWsplit : W^(2*m-3)=W^(m-2)*W^(m-1) := by
      rw [← Real.rpow_add hW]
      congr 1
      ring
    dsimp only [B,D]
    rw [hWsplit]
    calc
      _ = (W^(m-2)*|b|^(-(1/2):ℝ))*(W^(m-1)*|b|^(-1:ℝ)) := by ring
      _ ≤ (W^(m-2)*|b|^(-(1/2):ℝ))*(K*|b| * |b|^(-1:ℝ)) := by
        gcongr
      _ = _ := by
        rw [Real.rpow_neg_one]
        field_simp
  have hpoint (t : ℝ) (ht : t ∈ Icc u b) :
      |F t| ≤ C*(|t|^(3*a+2)+B*|t|^(-(3/2):ℝ)+D*|t|^a) := by
    have hT := abs_pos.mpr (ht.2.trans_lt hb).ne
    apply (hErr t ht).trans_eq
    change C*|t|^(-(3/2):ℝ)*(|t|^(3*a+7/2)+B+D*|t|^(a+3/2)) = _
    have H₁ : |t|^(-(3/2):ℝ)*|t|^(3*a+7/2)=|t|^(3*a+2) := by
      rw [← Real.rpow_add hT]
      congr 1
      ring
    have H₂ : |t|^(-(3/2):ℝ)*|t|^(a+3/2)=|t|^a := by
      rw [← Real.rpow_add hT]
      congr 1
      ring
    calc
      _ = C*( (|t|^(-(3/2):ℝ)*|t|^(3*a+7/2))+B*|t|^(-(3/2):ℝ)+
        D*(|t|^(-(3/2):ℝ)*|t|^(a+3/2))) := by ring
      _ = _ := by rw [H₁,H₂]
  have hI1 := RrChainD.strip2_powerIntegrable hub hb (3*a+2)
  have hI2 := (RrChainD.strip2_powerIntegrable hub hb (-(3/2):ℝ)).const_mul B
  have hI3 := (RrChainD.strip2_powerIntegrable hub hb a).const_mul D
  have hUpper {p : ℝ} (hp : 0 ≤ p) :
      (∫ t in u..b, |t|^p) ≤ |u|^(p+1) := by
    apply (RrChainD.strip2_powerIntegralUpper hub hb (show -1 < p by linarith)).trans
    exact div_le_self (by positivity) (by linarith)
  have hi₁ := hUpper (show 0 ≤ 3*a+2 by linarith)
  have hi₂ := RrChainD.strip2_powerIntegralLowerScale hub hb
    (show (-(3/2):ℝ) < -1 by norm_num)
  have hi₃ := (hUpper ha).trans (Real.rpow_le_one (abs_nonneg _) hu₁ (by linarith))
  have hi₂' : B*(∫ t in u..b, |t|^(-(3/2):ℝ)) ≤ 2*K*D := by
    have H : (∫ t in u..b, |t|^(-(3/2):ℝ)) ≤ 2*|b|^(-(1/2):ℝ) := by
      apply hi₂.trans_eq
      rw [show -(3/2:ℝ)+1=-(1/2) by norm_num]
      ring
    calc
      _ ≤ B*(2*|b|^(-(1/2):ℝ)) := mul_le_mul_of_nonneg_left H hB
      _ = 2*(B*|b|^(-(1/2):ℝ)) := by ring
      _ ≤ 2*(K*D) := by gcongr
      _ = _ := by ring
  have hI : |∫ t in u..b, F t| ≤ C*(∫ t in u..b,
      |t|^(3*a+2)+B*|t|^(-(3/2):ℝ)+D*|t|^a) := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs hub).trans
      (intervalIntegral.integral_mono_on hub hF.abs (((hI1.add hI2).add hI3).const_mul C) hpoint)
  rw [intervalIntegral.integral_add (hI1.add hI2) hI3,
    intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hI
  apply hI.trans
  apply mul_le_mul_of_nonneg_left _ hC
  rw [show 3*a+2+1=3*a+3 by ring] at hi₁
  calc
    _ ≤ |u|^(3*a+3)+2*K*D+D*1 :=
      add_le_add (add_le_add hi₁ hi₂') (mul_le_mul_of_nonneg_left hi₃ hD)
    _ = _ := by dsimp only [D]; ring

/-- RR-64-B2-SIDES, RR-64-B-C23 §3.1 and §5.3. The two matching
powers used in the scalar-error integrals follow from the actual
real-index power chart and the normalized corrected chart. The
comparison constant is fixed before the perturbation and chart. -/
theorem firstStrip_thirdLapseCurvePowers {n Λ : ℝ} (hΛ : Λ < 0) :
    ∃ K > 0, ∀ (c eps b left cap : ℝ),
      let a := (NCData.cEps c eps)^2
      let m := 1/(2*(1-a))
      let β := 2-NCData.alphaEps c eps
      let V := negativePowerChart (1-a) (NCData.vCurveEps c Λ eps b)
      3/4 ≤ a → a < 1 → (15/4 :ℝ) ≤ m → m ≤ n →
      b < 0 → |b| ≤ 1 → cap ≤ 0 → V ∈ Icc left cap →
      ∀ (H : ℝ → ℝ), ContinuousOn H (Icc left cap) →
        (∀ t ∈ Icc left cap, |H t| ≤ Real.log 2) →
        let W := |RrChainB.renormalizedV H cap V|
        |b|^β ≤ K*W ∧ W^(m-1) ≤ K*|b| := by
  let L := (1/64:ℝ)*min 1 (|Λ|^2)
  let M := max 1 (|Λ|^2)
  let K := max (2/L) ((2*M)^(n-1))
  have hLambdaAbs := abs_pos.mpr hΛ.ne
  have hL : 0 < L := mul_pos (by norm_num) (lt_min one_pos (pow_pos hLambdaAbs 2))
  have hL₁ : L ≤ 1 := by
    dsimp [L]
    linarith only [min_le_left (1:ℝ) (|Λ|^2)]
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨K,(div_pos (by norm_num) hL).trans_le (le_max_left _ _),?_⟩
  intro c eps b left cap a m β V ha ha₁ hm hmN hb hb₁ hcap hV H hH hBounds W
  let C := NCData.curveCoeffEps c Λ eps
  have ha₀ : 0 < a := by linarith only [ha]
  have hd : NCData.cEps c eps ≠ 0 := sq_pos_iff.mp ha₀
  have hT : 0 < |b| := abs_pos.mpr hb.ne
  have hC : L ≤ C := by
    have hZ : -(3:ℝ) ≤ NCData.zEps c eps := by
      change -(3:ℝ) ≤ -2-1/(2*a)
      have H := (div_le_one (show 0 < 2*a by positivity)).mpr (show 1 ≤ 2*a by linarith only [ha])
      linarith only [H]
    have h₄ : (1/64:ℝ) ≤ (4:ℝ)^(NCData.zEps c eps) := by
      have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hZ
      have hnorm : (4:ℝ)^(-(3:ℝ)) = 1/64 := by
        rw [Real.rpow_neg (by norm_num),Real.rpow_ofNat]
        norm_num
      rwa [hnorm] at ht
    have hp₀ : 0 ≤ 1/a := by positivity
    have hp₂ : 1/a ≤ 2 := (div_le_iff₀ ha₀).mpr (by linarith only [ha])
    have hLambdaPower : min 1 (|Λ|^2) ≤ |Λ|^(1/a) := by
      by_cases h : |Λ| ≤ 1
      · exact (min_le_right _ _).trans (by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_ge hLambdaAbs h hp₂)
      · exact (min_le_left _ _).trans (Real.one_le_rpow (le_of_not_ge h) hp₀)
    have ht := mul_le_mul h₄ hLambdaPower (by positivity) (by positivity)
    exact ht
  have hC₀ : 0 < C := hL.trans_le hC
  have hpowL : L ≤ C^(1-a) := by
    by_cases h : C ≤ 1
    · have hmono := Real.rpow_le_rpow_of_exponent_ge hC₀ h
        (show 1-a ≤ 1 by linarith only [ha])
      rw [Real.rpow_one] at hmono
      exact hC.trans hmono
    · exact hL₁.trans (Real.one_le_rpow (le_of_not_ge h) (sub_nonneg.mpr ha₁.le))
  have hpowM : C^(1-a) ≤ M := (firstStripPower_coefficient_uniform hΛ ha ha₁).2
  have hVform : |V|=C^(1-a)*|b|^β := by
    dsimp only [V]
    rw [firstStripPower_matchingCurve hΛ hd b, abs_neg, abs_of_nonneg (by positivity)]
  obtain ⟨hWL,hWU⟩ := RrChainB.rrF1ChDef_comparability hcap hV hH hBounds
  have hExp : 1 ≤ β*(m-1) := by
    have hβ : β=(1-a)*(a+2) := by dsimp [β,NCData.alphaEps,a]; ring
    have he : m*(1-a)=1/2 := by
      dsimp only [m]
      field_simp [sub_ne_zero.mpr ha₁.ne']
    have hm₀ : 0 < m := by linarith only [hm]
    have hp : 2*m ≤ (a+2)*(m-1) := by
      have Hm : 0 ≤ (a-3/4)*(m-1) := by
        exact mul_nonneg (sub_nonneg.mpr ha) (by linarith only [hm])
      nlinarith only [Hm,hm]
    apply (mul_le_mul_iff_right₀ hm₀).mp
    rw [mul_one,hβ,show m * ((1-a)*(a+2)*(m-1)) =
      (m*(1-a))*((a+2)*(m-1)) by ring,he]
    linarith only [hp]
  have hm₁ : 0 ≤ m-1 := by linarith only [hm]
  have hWpow : W ≤ (2*M)*|b|^β := by
    change |RrChainB.renormalizedV H cap V| ≤ _
    apply hWU.trans
    rw [hVform]
    calc
      _ = (2*C^(1-a))*|b|^β := by ring
      _ ≤ _ := by gcongr
  constructor
  · have h : (L/2)*|b|^β ≤ W := by
      calc
        _ = (1/2:ℝ)*(L*|b|^β) := by ring
        _ ≤ (1/2:ℝ)*(C^(1-a)*|b|^β) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowL (by positivity)) (by norm_num)
        _ ≤ _ := by rw [← hVform]; exact hWL
    have hk : |b|^β ≤ (2/L)*W := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hL).mpr (by nlinarith only [h])
    exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have hM₂ : 1 ≤ 2*M := by linarith only [hM]
    calc
      _ ≤ ((2*M)*|b|^β)^(m-1) := Real.rpow_le_rpow (abs_nonneg _) hWpow hm₁
      _ = (2*M)^(m-1)*|b|^(β*(m-1)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hT.le]
      _ ≤ (2*M)^(n-1)*|b| := by
        apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hM₂ (by linarith only [hmN]))
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hT hb₁ hExp
        · positivity
        · positivity
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hT.le

end CriticalCollapse.EpsChainB
