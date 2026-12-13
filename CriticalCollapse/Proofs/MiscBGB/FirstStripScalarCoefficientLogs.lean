module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarCoefficients
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCommonWave

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- IIF-PHI coefficient conversion (II-F-CLOSE sections 3.1 and 4.3).
A positive ratio with a bounded logarithmic error has an explicit
uniform upper bound and a linear error bound. -/
theorem firstStrip_log_ratio_bounds {x y M eps ell L : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hM : 0 ≤ M)
    (hScale : eps*ell ≤ L) (hLog : |Real.log x-Real.log y| ≤ M*eps*ell) :
    x/y ≤ Real.exp (M*L) ∧
      |x/y-1| ≤ Real.exp (M*L)*M*eps*ell := by
  have hBound : |Real.log x-Real.log y| ≤ M*L :=
    hLog.trans (by nlinarith only [mul_le_mul_of_nonneg_left hScale hM])
  have hEq : Real.exp (Real.log x-Real.log y) = x/y := by
    rw [Real.exp_sub,Real.exp_log hx,Real.exp_log hy]
  constructor
  · rw [← hEq]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hBound)
  · have hErr := (Rrx294.rrP_exp_sub_one hBound).trans
      (mul_le_mul_of_nonneg_left hLog (Real.exp_pos _).le)
    rw [hEq] at hErr
    simpa only [mul_assoc] using hErr

/-- IIF-PHI radius range (II-F-CLOSE section 3.2).
The radius difference and a single uniform epsilon cutoff give the
quarter-radius range required by both scalar integrating factors. -/
theorem firstStrip_scalar_radius_range {U a theta R eps r re : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hExp : 1 ≤ a+2-theta)
    (hR : 0 < R) (he : 0 ≤ eps) (heCut : eps ≤ (12*R)⁻¹)
    (hr : U/3 ≤ r) (hr' : r ≤ U)
    (hDiff : |re-r| ≤ R*eps*U^(a+2-theta)) :
    U/4 ≤ re ∧ re ≤ 5*U/4 := by
  have hp : U^(a+2-theta) ≤ U := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hU hU1 hExp
  have hsmall : R*eps ≤ 1/12 := by
    have hh := mul_le_mul_of_nonneg_left heCut hR.le
    have hEq : R*(12*R)⁻¹ = 1/12 := by field_simp
    rwa [hEq] at hh
  have hDiff' := hDiff.trans ((mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ R*eps)).trans
    (mul_le_mul_of_nonneg_right hsmall hU.le))
  constructor <;> linarith only [(abs_le.mp hDiff').1,(abs_le.mp hDiff').2,hr,hr',hU]

/-- IIF-PHI outgoing quotient coefficients (II-F-CLOSE section 4.3,
(c2)-(c4)). The own-chart error has only an incoming power loss; the
common-chart error has the separate sum of logarithms. Every ratio
and exponential factor is derived from the logarithmic radius data. -/
theorem iifPhi_outgoing_coefficients_from_logs
    {U a theta R eps M L N T ell ellTotal A r re v ve mu : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hR : 0 ≤ R)
    (he : 0 ≤ eps) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (hEllTotal : 1 ≤ ellTotal)
    (hExp : 0 ≤ a+1-theta)
    (hr : U/3 ≤ r) (hre : U/4 ≤ re)
    (hv : 0 < v) (hve : 0 < ve) (hmu : 0 < mu)
    (hOwnScale : eps*ell ≤ L) (hTotalScale : eps*ellTotal ≤ T)
    (hOwnLog : |Real.log (mu*ve)-Real.log v| ≤ M*eps*ell)
    (hMuLog : |Real.log mu| ≤ N*eps*ellTotal)
    (hEllCompare : ell ≤ ellTotal)
    (hDiff : |re-r| ≤ R*eps*U^(a+2-theta))
    (hV : v ≤ A) :
    |mu*ve/re| ≤ 4*Real.exp (M*L)*A/U ∧
    |mu*ve/re-v/r| ≤ (4*A/U)*
      (Real.exp (M*L)*M*eps*ell+3*R*eps*U^(a+1-theta)) ∧
    |ve/re-v/r| ≤ (4*A/U)*
      (Real.exp ((M+N)*T)*(M+N)+3*R)*eps*ellTotal := by
  have hre0 := (by positivity : 0 < U/4).trans_le hre
  have hOwn := firstStrip_log_ratio_bounds (mul_pos hmu hve) hv hM hOwnScale hOwnLog
  have hCommonLog := iifR_common_radial_log hve hmu hM he hEllCompare hOwnLog hMuLog
  have hCommon := firstStrip_log_ratio_bounds hve hv (add_nonneg hM hN) hTotalScale hCommonLog
  have hRadius : (3/U)*|re-r| ≤ 3*R*eps*U^(a+1-theta) := by
    calc
      _ ≤ (3/U)*(R*eps*U^(a+2-theta)) := mul_le_mul_of_nonneg_left hDiff (by positivity)
      _ = _ := by
        rw [show a+1-theta = (a+2-theta)-1 by ring,Real.rpow_sub hU (a+2-theta) 1,Real.rpow_one]
        ring
  have hRadiusTotal : (3/U)*|re-r| ≤ 3*R*eps*ellTotal := by
    apply hRadius.trans
    have hp := Real.rpow_le_one hU.le hU1 hExp
    calc
      _ ≤ 3*R*eps*1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hEllTotal (by positivity)
  have hQuot (x : ℝ) : |x/re-v/r| ≤ (4*A/U)*(|x/v-1|+(3/U)*|re-r|) := by
    have hh := iifPhi_outgoing_radius_coefficient_sub (e := x/v) (v := v) hU hr hre
    rw [div_mul_cancel₀ x hv.ne',abs_of_pos hv] at hh
    apply hh.trans
    have hCoeff : v*(4/U) ≤ 4*A/U := by
      convert mul_le_mul_of_nonneg_right hV (show 0 ≤ 4/U by positivity) using 1 <;> ring
    exact mul_le_mul_of_nonneg_right hCoeff (by positivity)
  refine ⟨?_,(hQuot (mu*ve)).trans ?_,(hQuot ve).trans ?_⟩
  · rw [abs_div,abs_of_pos (mul_pos hmu hve),abs_of_pos hre0]
    have hx : mu*ve ≤ Real.exp (M*L)*v := (div_le_iff₀ hv).1 hOwn.1
    calc
      _ ≤ (Real.exp (M*L)*A)/(U/4) := div_le_div₀ (by positivity)
        (hx.trans (mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le)) (by positivity) hre
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_left (add_le_add hOwn.2 hRadius) (by positivity)
  · have hh := add_le_add hCommon.2 hRadiusTotal
    have hEq : Real.exp ((M+N)*T)*(M+N)*eps*ellTotal+3*R*eps*ellTotal =
        (Real.exp ((M+N)*T)*(M+N)+3*R)*eps*ellTotal := by ring
    rw [hEq] at hh
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*A/U by positivity)
    simpa only [mul_assoc] using hm

/-- IIF-PHI common incoming quotient (II-F-CLOSE section 4.3,
(c0),(c1'),(c5)). The inverse chart multiplier and its linear error are
derived from its logarithm. Combining them with the sharp incoming
radius differences gives both coefficients in the Q equation. -/
theorem iifPhi_incoming_coefficients_from_logs
    {U a theta R eps N T ell r re u ue mu : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ha : a ≤ 1) (ht : theta ≤ 2)
    (hExp : 0 ≤ a+1-theta)
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hEll : 1 ≤ ell) (hmu : 0 < mu) (hScale : eps*ell ≤ T)
    (hLogMu : |Real.log mu| ≤ N*eps*ell)
    (hr : U/3 ≤ r) (hre : U/4 ≤ re) (hu : |u| ≤ 1)
    (hDiff : |re-r| ≤ R*eps*U^(a+2-theta))
    (hDiffU : |ue-u| ≤ R*eps*U^(2-theta)) :
    mu⁻¹ ≤ Real.exp (N*T) ∧
    |mu⁻¹-1| ≤ Real.exp (N*T)*N*eps*ell ∧
    |ue/re*mu⁻¹| ≤ (4*(1+R)*Real.exp (N*T))*U⁻¹ ∧
    |ue/re*mu⁻¹-u/r| ≤ (16*R*Real.exp (N*T)+3*Real.exp (N*T)*N)*eps*U⁻¹*ell := by
  have hLogInv : |Real.log (mu⁻¹)-Real.log 1| ≤ N*eps*ell := by
    simpa only [Real.log_inv,Real.log_one,sub_zero,abs_neg] using hLogMu
  have hInv := firstStrip_log_ratio_bounds (inv_pos.mpr hmu) zero_lt_one hN hScale hLogInv
  simp only [div_one] at hInv
  have hIncoming := iifPhi_incoming_radius_coefficients hU hU1 ha ht he he1 hR hr hre hu hDiff hDiffU
  have hr0 := (by positivity : 0 < U/3).trans_le hr
  have hAb : |u/r| ≤ 3*U⁻¹ := by
    rw [abs_div,abs_of_pos hr0]
    calc
      _ ≤ 1/(U/3) := div_le_div₀ (by norm_num) hu (by positivity) hr
      _ = _ := by ring
  have hFirst : |ue/re*mu⁻¹| ≤ (4*(1+R)*Real.exp (N*T))*U⁻¹ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hmu)]
    convert mul_le_mul hIncoming.1 hInv.1 (inv_nonneg.mpr hmu.le) (by positivity) using 1 <;> ring
  have hp : U^(a-theta) ≤ U⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [hExp])
  have hSub := abs_add_le ((ue/re-u/r)*mu⁻¹) ((u/r)*(mu⁻¹-1))
  rw [show (ue/re-u/r)*mu⁻¹+(u/r)*(mu⁻¹-1) = ue/re*mu⁻¹-u/r by ring,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hmu)] at hSub
  have hTerm1 : |ue/re-u/r| *mu⁻¹ ≤ (16*R*Real.exp (N*T))*eps*U⁻¹*ell := by
    calc
      _ ≤ (16*R*eps*U^(a-theta))*Real.exp (N*T) :=
        mul_le_mul hIncoming.2 hInv.1 (inv_nonneg.mpr hmu.le) (by positivity)
      _ ≤ (16*R*eps*U⁻¹)*Real.exp (N*T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (Real.exp_pos _).le
      _ ≤ ((16*R*eps*U⁻¹)*Real.exp (N*T))*ell :=
        le_mul_of_one_le_right (by positivity) hEll
      _ = _ := by ring
  have hTerm2 : |u/r| *|mu⁻¹-1| ≤ (3*Real.exp (N*T)*N)*eps*U⁻¹*ell := by
    convert mul_le_mul hAb hInv.2 (abs_nonneg _) (by positivity : 0 ≤ 3*U⁻¹) using 1 <;> ring
  refine ⟨hInv.1,hInv.2,hFirst,?_⟩
  have hh := hSub.trans (add_le_add hTerm1 hTerm2)
  convert hh using 1 <;> ring

end CriticalCollapse.MiscBGB
