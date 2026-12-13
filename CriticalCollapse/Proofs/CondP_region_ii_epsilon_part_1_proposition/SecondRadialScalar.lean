module

public import Mathlib
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCommonWave
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialCharacteristic

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedScalarLossPlacement. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

/-- RIIE1-D2SHARP (RR-63D-64C1 §3.4(b)): converting the paired
double-null scalar derivative to the radial quotient preserves the
placement of the outgoing loss. The radius-Jacobian perturbation
costs only the incoming weight. The outgoing profile can vanish. -/
theorem retained_scalar_loss_placement
    {X Y incoming outgoing l m C eps rv rvE pv pvE : ℝ}
    (hY : 0 ≤ Y) (hd : 0 < X+Y)
    (hi : 0 ≤ incoming)
    (hl : 0 ≤ l) (hC : 1 ≤ C)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hr : (X+Y)/C ≤ rv)
    (hRatio : |rv/rvE| ≤ C) (hRatioDiff : |rv/rvE-1| ≤ C*eps*l)
    (hp : |pv| ≤ C*(X*incoming+outgoing))
    (hdp : |pvE-(1-eps)*pv| ≤ C*eps*(l*X*incoming+m*outgoing)) :
    |pvE/rvE-(1-eps)*(pv/rv)| ≤
      C^3*eps*(2*l*incoming+(l+m)*(outgoing/(X+Y))) := by
  have hC0 : 0 < C := by linarith
  have hr0 : 0 < rv := (div_pos hd hC0).trans_le hr
  have hEinv : rv⁻¹ ≤ C/(X+Y) := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hr0 hd).mpr
    have hh := (div_le_iff₀ hC0).mp hr
    simpa only [mul_one,mul_comm] using hh
  have hk : |1-eps| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-eps)]
    linarith
  have hdivide (x : ℝ) {B : ℝ} (hx : |x| ≤ B) : |x/rv| ≤ B*C/(X+Y) := by
    rw [abs_div,abs_of_pos hr0,div_eq_mul_inv]
    exact (mul_le_mul hx hEinv (inv_nonneg.mpr hr0.le) ((abs_nonneg _).trans hx)).trans_eq
      (by rw [mul_div_assoc])
  have hx : X/(X+Y) ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right hY)
  have hPure : X*incoming/(X+Y) ≤ incoming := by
    simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right hx hi
  have hp' := hdivide pv hp
  have hdp' := hdivide (pvE-(1-eps)*pv) hdp
  have hPv : |pv/rv| ≤ C^2*(incoming+outgoing/(X+Y)) := by
    apply hp'.trans
    rw [show C*(X*incoming+outgoing)*C/(X+Y) =
      C^2*(X*incoming/(X+Y)+outgoing/(X+Y)) by ring]
    gcongr
  have hDp : |(pvE-(1-eps)*pv)/rv| ≤ C^2*eps*(l*incoming+m*(outgoing/(X+Y))) := by
    apply hdp'.trans
    rw [show C*eps*(l*X*incoming+m*outgoing)*C/(X+Y) =
      C^2*eps*(l*(X*incoming/(X+Y))+m*(outgoing/(X+Y))) by ring]
    gcongr
  calc
    _ = |rv/rvE*((pvE-(1-eps)*pv)/rv)+(1-eps)*(rv/rvE-1)*(pv/rv)| := by
      congr 1
      by_cases hzero : rvE = 0
      · simp [hzero]
        ring
      · field_simp [hr0.ne',hzero]
        ring
    _ ≤ |rv/rvE| * |(pvE-(1-eps)*pv)/rv| + |1-eps| * |rv/rvE-1| * |pv/rv| := by
      simpa only [abs_mul] using abs_add_le
        (rv/rvE*((pvE-(1-eps)*pv)/rv)) ((1-eps)*(rv/rvE-1)*(pv/rv))
    _ ≤ C*(C^2*eps*(l*incoming+m*(outgoing/(X+Y))))+
        1*(C*eps*l)*(C^2*(incoming+outgoing/(X+Y))) := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedIIFRows. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

/-- The IIF scalar bounds preserve separate incoming and outgoing losses when
passed to the common radial quotient in review C-AQ. -/
theorem retained_iif_scalar_rows
    {n U W a theta eta loss B eps phiV phiVE Vratio VratioE NE N : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hθ : 0 < theta)
    (hη : 0 < eta) (hLoss : 2*theta ≤ loss) (ha : -1 ≤ a)
    (hB : 1 ≤ B) (he₀ : 0 ≤ eps) (he₁ : eps ≤ 1) :
    let X := U^(a+2)
    let Y := W^(2*n-1)
    let b := W^(-n)*U^(-(1/2 : ℝ))*min 1 (Y/X)
    let l := U^(-loss)
    let m := l*W^(-eta)
    ∀ ell : ℝ,
      ell ≤ B*eta⁻¹*W^(-eta) →
      (X+Y)/B ≤ Vratio →
      |Vratio/VratioE| ≤ B →
      |Vratio/VratioE-1| ≤ B*eps*l →
      |phiV| ≤ B*(U^(a+1)+W^(n-1)*U^(-(1/2 : ℝ))) →
      |phiVE-(1-eps)*phiV| ≤
        B*theta⁻¹^2*eps*(U^(a+1-2*theta)+ell*W^(n-1)*U^(-(1/2 : ℝ))) →
      |NE-(1-eps)*N| ≤ B*theta⁻¹^2*eps*U^((a-1)/2-2*theta) →
      let C := (2*(B^2*(1+theta⁻¹^2*(1+eta⁻¹))))^3
      |phiVE/VratioE-(1-eps)*(phiV/Vratio)| ≤ C*eps*(l*U^(-(1 : ℝ))+(l+m)*b) ∧
      |NE-(1-eps)*N| ≤ C*eps*l*U^(-(1 : ℝ)) := by
  intro X Y b l m ell hell hR hRatio hRatioErr hphi hDelta hN
  let C₁ := B^2*(1+theta⁻¹^2*(1+eta⁻¹))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hB₂ : B ≤ B^2 := by nlinarith only [mul_nonneg hB₀ (sub_nonneg.mpr hB)]
  have hC₁ : 1 ≤ C₁ := by
    exact hB.trans (hB₂.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))))
  have hBC : B ≤ C₁ := hB₂.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity)))
  have hLoss₀ : 0 ≤ loss := (by positivity : 0 ≤ 2*theta).trans hLoss
  have hL₁ : 1 ≤ l := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU₁ (neg_nonpos.mpr hLoss₀)
  have hθC : B*theta⁻¹^2 ≤ C₁ := by
    dsimp only [C₁]
    nlinarith only [mul_le_mul_of_nonneg_right hB₂ (show 0 ≤ theta⁻¹^2 by positivity),
      show 0 ≤ B^2*theta⁻¹^2*eta⁻¹ by positivity, sq_nonneg B]
  have hηC : B*theta⁻¹^2*(B*eta⁻¹) ≤ C₁ := by
    dsimp only [C₁]
    nlinarith only [sq_nonneg B,show 0 ≤ B^2*theta⁻¹^2 by positivity]
  let out := W^(n-1)*U^(-(1/2 : ℝ))
  let inn := U^(-(1 : ℝ))
  have hInn : X*inn = U^(a+1) := by
    dsimp only [X,inn]
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have hInLoss : U^(a+1-2*theta) ≤ l*(X*inn) := by
    rw [hInn]
    dsimp only [l]
    rw [← Real.rpow_add hU]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
  have hOutLoss : ell*out ≤ (B*eta⁻¹)*(m*out) := by
    have ho := mul_le_mul_of_nonneg_right hell (show 0 ≤ out by dsimp only [out]; positivity)
    refine ho.trans ?_
    dsimp only [m]
    calc
      _ = (B*eta⁻¹)*(1*W^(-eta)*out) := by ring
      _ ≤ _ := by gcongr
  have hphi' : |phiV| ≤ C₁*(X*inn+out) := by
    rw [hInn]
    exact hphi.trans (by gcongr)
  have hDelta' : |phiVE-(1-eps)*phiV| ≤ C₁*eps*(l*X*inn+m*out) := by
    apply hDelta.trans
    rw [mul_assoc ell]
    calc
      _ ≤ B*theta⁻¹^2*eps*(l*(X*inn)+(B*eta⁻¹)*(m*out)) := by gcongr
      _ = (B*theta⁻¹^2)*eps*(l*X*inn)+(B*theta⁻¹^2*(B*eta⁻¹))*eps*(m*out) := by ring
      _ ≤ C₁*eps*(l*X*inn)+C₁*eps*(m*out) := by gcongr
      _ = _ := by ring
  have hX : 0 < X := Real.rpow_pos_of_pos hU _
  have hY : 0 < Y := Real.rpow_pos_of_pos hW _
  have hr : (X+Y)/C₁ ≤ Vratio :=
    (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hB) hBC).trans hR
  have hq := retained_scalar_loss_placement hY.le (add_pos hX hY)
    (show 0 ≤ inn by dsimp only [inn]; positivity) (zero_le_one.trans hL₁) hC₁ he₀ he₁ hr
    (hRatio.trans hBC) (hRatioErr.trans (by gcongr)) hphi' hDelta'
  have hout : out/(X+Y) ≤ b := by
    have hYeq : W^(-n)*Y = W^(n-1) := by
      dsimp only [Y]
      rw [← Real.rpow_add hW]
      congr 1
      ring
    have hfrac : Y/(X+Y) ≤ min 1 (Y/X) := le_min
      ((div_le_one (add_pos hX hY)).mpr (le_add_of_nonneg_left hX.le))
      (div_le_div_of_nonneg_left hY.le hX (le_add_of_nonneg_right hY.le))
    calc
      _ = W^(-n)*U^(-(1/2 : ℝ))*(Y/(X+Y)) := by
        dsimp only [out]
        rw [← hYeq]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)
  let C := (2*C₁)^3
  have hC₀ : 2*C₁^3 ≤ C := by dsimp only [C]; nlinarith only [show 0 ≤ C₁^3 by positivity]
  have hCC : C₁ ≤ C := (le_mul_of_one_le_left (by positivity : 0 ≤ C₁) (by norm_num : 1 ≤ (2 : ℝ))).trans
    (le_self_pow₀ (by linarith only [hC₁] : 1 ≤ 2*C₁) (by norm_num : 3 ≠ 0))
  constructor
  · apply hq.trans
    calc
      _ ≤ C₁^3*eps*(2*l*inn+(l+m)*b) := by gcongr
      _ ≤ C₁^3*eps*(2*(l*inn+(l+m)*b)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [show 0 ≤ (l+m)*b by dsimp only [b,m]; positivity]
      _ = (2*C₁^3)*eps*(l*inn+(l+m)*b) := by ring
      _ ≤ _ := by gcongr
  · apply hN.trans
    have hx : U^((a-1)/2-2*theta) ≤ l*inn := by
      dsimp only [l,inn]
      rw [← Real.rpow_add hU]
      exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
    calc
      _ ≤ C*eps*(l*inn) := mul_le_mul
        (mul_le_mul_of_nonneg_right (hθC.trans hCC) he₀) hx (by positivity) (by positivity)
      _ = _ := by ring

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.MiscBGB.FirstStripScalarCoefficients. -/
namespace CriticalCollapse.MiscBGB.FirstStripD2
open CriticalCollapse.RiiEps.FirstStripD2

/-- First-strip scalar transport (II-F-CLOSE §4.3).
The reciprocal radius term in a difference of quotients is controlled
by the radius difference itself. -/
theorem firstStrip_abs_quotient_sub {r re x xe : ℝ}
    (hr : 0 < r) (hre : 0 < re) :
    |xe / re - x / r| ≤ |xe - x| / re + |x| * |re - r| / (r * re) := by
  rw [show xe/re-x/r = (xe-x)/re - x*(re-r)/(r*re) by field_simp; ring]
  have hh : |(xe-x)/re - x*(re-r)/(r*re)| ≤ |(xe-x)/re| + |x*(re-r)/(r*re)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((xe-x)/re) (-(x*(re-r)/(r*re)))
  simpa only [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hre] using hh

/-- First-strip scalar transport (II-F-CLOSE §4.3, c0 and c1').
The first two IIF-R estimates control the incoming coefficient and
the difference of incoming coefficients in the scalar wave equation. -/
theorem iifPhi_incoming_radius_coefficients {U a theta eps R r re u ue : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ha : a ≤ 1) (ht : theta ≤ 2)
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hR : 0 ≤ R)
    (hr : U/3 ≤ r) (hre : U/4 ≤ re) (hu : |u| ≤ 1)
    (hDiff : |re-r| ≤ R * eps * U ^ (a+2-theta))
    (hDiffU : |ue-u| ≤ R * eps * U ^ (2-theta)) :
    |ue / re| ≤ (4 * (1+R)) * U⁻¹ ∧
    |ue / re - u / r| ≤ 16 * R * eps * U ^ (a-theta) := by
  have hr0 := (show 0 < U/3 by positivity).trans_le hr
  have hre0 := (show 0 < U/4 by positivity).trans_le hre
  have hp := Real.rpow_le_one hU.le hU1 (sub_nonneg.mpr ht)
  have hDiffU' : |ue-u| ≤ R := by
    calc
      _ ≤ R * eps * U ^ (2-theta) := hDiffU
      _ ≤ R * 1 * 1 := by gcongr
      _ = _ := by ring
  have hx : |ue| ≤ 1+R := by
    have hh := abs_add_le (ue-u) u
    rw [sub_add_cancel] at hh
    linarith only [hh,hDiffU',hu]
  have hFirst : |ue-u| / re ≤ 4 * R * eps * U ^ (a-theta) := by
    calc
      _ ≤ (R * eps * U ^ (2-theta)) / (U/4) := div_le_div₀ (by positivity) hDiffU (by positivity) hre
      _ = 4 * R * eps * U ^ (1-theta) := by
        rw [show (1-theta:ℝ) = (2-theta)-1 by ring, Real.rpow_sub hU (2-theta) 1, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [ha])) (by positivity)
  have hSecond : |u| * |re-r| / (r*re) ≤ 12 * R * eps * U ^ (a-theta) := by
    calc
      _ ≤ 1 * (R * eps * U ^ (a+2-theta)) / ((U/3)*(U/4)) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul hu hDiff (abs_nonneg _) zero_le_one) (by positivity)
          (mul_le_mul hr hre (by positivity) hr0.le)
      _ = _ := by
        rw [show a-theta = (a+2-theta)-2 by ring, Real.rpow_sub hU (a+2-theta) 2, Real.rpow_two]
        ring
  refine ⟨?_, (firstStrip_abs_quotient_sub hr0 hre0).trans ?_⟩
  · rw [abs_div, abs_of_pos hre0]
    calc
      _ ≤ (1+R) / (U/4) := div_le_div₀ (by positivity) hx (by positivity) hre
      _ = _ := by ring
  · nlinarith only [hFirst, hSecond]

/-- First-strip scalar transport (II-F-CLOSE §4.3, c3 and c4).
Compare the outgoing radius quotients after substituting the exact
radial ratio e, in either the own chart or the common chart. -/
theorem iifPhi_outgoing_radius_coefficient_sub
    {U r re v e : ℝ} (hU : 0 < U) (hr : U/3 ≤ r) (hre : U/4 ≤ re) :
    |(e*v) / re - v / r| ≤ |v| * (4 / U) *
      (|e-1| + (3 / U) * |re-r|) := by
  have hr0 := (show 0 < U/3 by positivity).trans_le hr
  have hre0 := (show 0 < U/4 by positivity).trans_le hre
  have hEq : (e*v) / re - v / r = (v/re) * ((e-1) - (re-r)/r) := by
    field_simp
    ring
  rw [hEq, abs_mul, abs_div, abs_of_pos hre0]
  have hDiff : |re-r| / r ≤ (3/U) * |re-r| := by
    calc
      _ ≤ |re-r| / (U/3) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hr
      _ = _ := by ring
  have hCoeff : |v| / re ≤ |v| * (4/U) := by
    calc
      _ ≤ |v| / (U/4) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hre
      _ = _ := by ring
  have hSource : |(e-1) - (re-r)/r| ≤ |e-1| + (3/U) * |re-r| := by
    have hh : |(e-1) - (re-r)/r| ≤ |e-1| + |(re-r)/r| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (e-1) (-((re-r)/r))
    apply hh.trans
    rw [abs_div, abs_of_pos hr0]
    exact add_le_add_right hDiff _
  exact mul_le_mul hCoeff hSource (abs_nonneg _) (by positivity)

end CriticalCollapse.MiscBGB.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.MiscBGB.FirstStripScalarCoefficientLogs. -/
namespace CriticalCollapse.MiscBGB.FirstStripD2
open CriticalCollapse.RiiEps.FirstStripD2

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

end CriticalCollapse.MiscBGB.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Scalar. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.MiscBGB.FirstStripD2 CriticalCollapse.RiiEps.FirstStripD2

open Set RiiEps MiscBGB

/-- Convert a logarithmic defect using the strip's epsilon-weighted log bound. -/
theorem d2sharp_log_rows {s loss B e L d de : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hloss : 0 < loss) (hB : 0 ≤ B)
    (he : 0 ≤ e) (hd : 0 < d) (hde : 0 < de) :
    let ell := 1+Real.log (1/s)
    e*ell ≤ L → |Real.log de - Real.log d| ≤ B*e*ell →
    d/de ≤ Real.exp (B*L) ∧ de/d ≤ Real.exp (B*L) ∧
    |d/de-1| ≤ (Real.exp (B*L)*B*(1+1/loss))*e*s^(-loss) ∧
    |de-d| ≤ (Real.exp (B*L)*B*(1+1/loss))*e*s^(-loss)*|d| := by
  intro ell hScale hLog
  have hRev : |Real.log d-Real.log de| ≤ B*e*ell := (abs_sub_comm _ _).trans_le hLog
  have h₁ := firstStrip_log_ratio_bounds hd hde hB hScale hRev
  have h₂ := firstStrip_log_ratio_bounds hde hd hB hScale hLog
  have hel : ell ≤ (1+1/loss)*s^(-loss) := by
    simpa only [ell,one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos hs.le hs1),
      pow_one,Nat.cast_one,one_mul,mul_one] using logarithmic_power_loss 1 hs hs1 hloss
  have hh := mul_le_mul_of_nonneg_left hel (by positivity : 0 ≤ Real.exp (B*L)*B*e)
  refine ⟨h₁.1,h₂.1,(h₁.2.trans hh).trans_eq (by ring),?_⟩
  have hh' : |de/d-1| ≤ (Real.exp (B*L)*B*(1+1/loss))*e*s^(-loss) :=
    (h₂.2.trans hh).trans_eq (by ring)
  rw [show de-d = (de/d-1)*d by field_simp,abs_mul]
  exact mul_le_mul_of_nonneg_right hh' (abs_nonneg _)

/-- The outgoing quotient size follows from the lower radius weight, with separate
radial and angular pieces. -/
theorem d2sharp_scalar_quotient {n s W a B f d : ℝ}
    (hs : 0 < s) (hW : 0 < W) (hB : 0 < B) :
    let X := s^(a+2)
    let Y := W^(2*n-1)
    let A := s^(-(1 : ℝ))
    let Z := W^(-n)*s^(-(1/2 : ℝ))*min 1 (Y/X)
    (X+Y)/B ≤ d →
    |f| ≤ B*(s^(a+1)+W^(n-1)*s^(-(1/2 : ℝ))) →
    |f/d| ≤ B^2*(A+Z) := by
  intro X Y A Z hd hf
  have hX : 0 < X := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hW _
  have hD := add_pos hX hY
  have hd0 : 0 < d := (div_pos hD hB).trans_le hd
  have hi : X*A = s^(a+1) := by
    dsimp [X,A]
    rw [← Real.rpow_add hs]
    congr 1
    ring
  let c := W^(-n)*s^(-(1/2 : ℝ))
  have hj : Y*c = W^(n-1)*s^(-(1/2 : ℝ)) := by
    dsimp [Y,c]
    rw [← mul_assoc, ← Real.rpow_add hW]
    congr 2
    ring
  have hX' : X/(X+Y) ≤ 1 := (div_le_one hD).2 (le_add_of_nonneg_right hY.le)
  have hY' : Y/(X+Y) ≤ min 1 (Y/X) :=
    le_min ((div_le_one hD).2 (le_add_of_nonneg_left hX.le))
      (div_le_div_of_nonneg_left hY.le hX (le_add_of_nonneg_right hY.le))
  rw [abs_div,abs_of_pos hd0]
  calc
    _ ≤ (B*(X*A+Y*c))/((X+Y)/B) :=
      div_le_div₀ (by dsimp [A,c]; positivity) (by simpa only [hi,hj] using hf) (div_pos hD hB) hd
    _ = B^2*((X/(X+Y))*A+(Y/(X+Y))*c) := by
      field_simp [hB.ne',hD.ne']
    _ ≤ B^2*(A+Z) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
      refine add_le_add ?_ ?_
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hX' (by positivity : 0 ≤ A)
      · change _ ≤ c*min 1 (Y/X)
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_right hY' (by dsimp [c]; positivity)

/-- Size and difference rows for the scaled Bondi quotients. The scaling absorbs the
incoming factor from the first-order scalar error. -/
theorem d2sharp_scalar_rows {n a θ loss B E : ℝ}
    (ha : -1 ≤ a) (hθ : 0 < θ) (hloss : 2*θ ≤ loss)
    (hB : 1 ≤ B) (hE : 0 ≤ E) :
    ∃ C ≥ (1 : ℝ), ∀ {s W e f fe d de N Ne : ℝ},
      0 < s → s ≤ 1 → 0 < W → W ≤ 1 → e ∈ Icc 0 1 →
      let ell := 1+Real.log (1/W)
      let X := s^(a+2)
      let Y := W^(2*n-1)
      let A := s^(-(1 : ℝ))
      let Z := W^(-n)*s^(-(1/2 : ℝ))*min 1 (Y/X)
      let l := s^(-loss)
      let m := l*W^(-loss)
      let ρ := s^(2*θ)
      e*ell ≤ E →
      (X+Y)/B ≤ d → (X+Y)/B ≤ de →
      |d/de| ≤ B → |d/de-1| ≤ B*e*l →
      |f| ≤ B*(s^(a+1)+W^(n-1)*s^(-(1/2 : ℝ))) →
      |fe-(1-e)*f| ≤ B*θ⁻¹^2*e*(s^(a+1-2*θ)+ell*W^(n-1)*s^(-(1/2 : ℝ))) →
      |N| ≤ B*A → |Ne-(1-e)*N| ≤ B*θ⁻¹^2*e*s^((a-1)/2-2*θ) →
      |ρ*(f/d)| ≤ C*(A+Z) ∧ |ρ*(fe/de)| ≤ C*(A+Z) ∧ |ρ*N| ≤ C*A ∧
      |ρ*(fe/de)-(1-e)*(ρ*(f/d))| ≤ C*e*(l*A+(l+m)*Z) ∧
      |ρ*Ne-(1-e)*(ρ*N)| ≤ C*e*l*A := by
  have hB0 := zero_lt_one.trans_le hB
  have hl : 0 < loss := (by positivity : 0 < 2*θ).trans_le hloss
  let H := B+B*θ⁻¹^2*(1+E)+loss+1
  have hBH : B ≤ H := by
    dsimp only [H]
    linarith only [hl,show 0 ≤ B*θ⁻¹^2*(1+E) by positivity]
  have hH : 1 ≤ H := hB.trans hBH
  let Cf := (2*(H^2*(1+θ⁻¹^2*(1+loss⁻¹))))^3
  have hCf : 0 ≤ Cf := by dsimp only [Cf]; positivity
  let C := H^2+Cf+1
  have hH2C : H^2 ≤ C :=
    (le_add_of_nonneg_right hCf).trans (le_add_of_nonneg_right zero_le_one)
  have hCfC : Cf ≤ C :=
    (le_add_of_nonneg_left (sq_nonneg H)).trans (le_add_of_nonneg_right zero_le_one)
  have hC : 1 ≤ C := (one_le_pow₀ hH).trans hH2C
  refine ⟨C,hC,?_⟩
  intro s W e f fe d de N Ne hs hs1 hW hW1 he ell X Y A Z l m ρ hEps hd hde hRatio hRel hf hP hN hQ
  have he0 : 0 ≤ e := he.1
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hs.le _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hs.le hs1 (by positivity)
  let T := W^(n-1)*s^(-(1/2 : ℝ))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hWidth : 0 ≤ ell := by
    dsimp only [ell]
    rw [one_div,Real.log_inv]
    linarith only [Real.log_nonpos hW.le hW1]
  have hPow : ρ*s^(a+1-2*θ) = s^(a+1) := by
    dsimp [ρ]
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hP' : |ρ*fe-(1-e)*(ρ*f)| ≤ H*θ⁻¹^2*e*(s^(a+1-2*θ)+ell*T) := by
    rw [show ρ*fe-(1-e)*(ρ*f) = ρ*(fe-(1-e)*f) by ring,
      abs_mul,abs_of_nonneg hρ]
    apply ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)).trans_eq (one_mul _)).trans
    exact hP.trans (by dsimp [T]; rw [mul_assoc ell]; gcongr)
  have hf' : |ρ*f| ≤ H*(s^(a+1)+T) := by
    rw [abs_mul,abs_of_nonneg hρ]
    exact ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)).trans_eq (one_mul _)).trans
      (hf.trans (by dsimp [T]; gcongr))
  have hfe' : |ρ*fe| ≤ H*(s^(a+1)+T) := by
    have he' : |1-e| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr he.2)]; linarith only [he.1]
    have hp : |ρ*(fe-(1-e)*f)| ≤ B*θ⁻¹^2*(s^(a+1)+E*T) := by
      rw [abs_mul,abs_of_nonneg hρ]
      calc
        _ ≤ ρ*(B*θ⁻¹^2*e*(s^(a+1-2*θ)+ell*T)) :=
          mul_le_mul_of_nonneg_left (by simpa only [T,mul_assoc] using hP) hρ
        _ = B*θ⁻¹^2*(e*(ρ*s^(a+1-2*θ))+(e*ell)*(ρ*T)) := by ring
        _ ≤ _ := by
          rw [hPow]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add
            ((mul_le_mul_of_nonneg_right he.2 (Real.rpow_nonneg hs.le _)).trans_eq (one_mul _))
            (mul_le_mul hEps ((mul_le_mul_of_nonneg_right hρ1 hT).trans_eq (one_mul _))
              (mul_nonneg hρ hT) hE)
    calc
      _ = |ρ*(fe-(1-e)*f)+(1-e)*(ρ*f)| := by congr 1; ring
      _ ≤ |ρ*(fe-(1-e)*f)|+|1-e| *|ρ*f| := by
        simpa only [abs_mul] using abs_add_le (ρ*(fe-(1-e)*f)) ((1-e)*(ρ*f))
      _ ≤ B*θ⁻¹^2*(s^(a+1)+E*T)+B*(s^(a+1)+T) := by
        refine add_le_add hp ?_
        rw [abs_mul, abs_of_nonneg hρ]
        exact ((mul_le_mul he' (mul_le_mul_of_nonneg_right hρ1 (abs_nonneg f))
          (mul_nonneg hρ (abs_nonneg _)) zero_le_one).trans_eq (by simp)).trans hf
      _ ≤ H*(s^(a+1)+T) := by
        dsimp only [H]
        have hs0 := Real.rpow_nonneg hs.le (a+1)
        nlinarith only [show 0 ≤ B*θ⁻¹^2*E*s^(a+1) by positivity,
          show 0 ≤ B*θ⁻¹^2*T by positivity,show 0 ≤ (loss+1)*(s^(a+1)+T) by positivity]
  have hEll : ell ≤ H*loss⁻¹*W^(-loss) := by
    have h := logarithmic_power_loss 1 hW hW1 hl
    have heq : ell = 1+|Real.log W| := by
      simp [ell,one_div,Real.log_inv,abs_of_nonpos (Real.log_nonpos hW.le hW1)]
    rw [heq]
    have hh : 1+1/loss ≤ H*loss⁻¹ := by
      rw [← div_eq_mul_inv,one_add_div (ne_of_gt hl)]
      exact div_le_div_of_nonneg_right (by
        dsimp only [H]
        linarith only [hB, show 0 ≤ B*θ⁻¹^2*(1+E) by positivity]) hl.le
    exact (by simpa only [pow_one,Nat.cast_one,one_mul,mul_one] using h :
        1+|Real.log W| ≤ (1+1/loss)*W^(-loss)).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))
  have hR : (X+Y)/H ≤ d := (div_le_div_of_nonneg_left (by dsimp [X,Y]; positivity) hB0 hBH).trans hd
  have hRe : (X+Y)/H ≤ de := (div_le_div_of_nonneg_left (by dsimp [X,Y]; positivity) hB0 hBH).trans hde
  have hQ' : |ρ*Ne-(1-e)*(ρ*N)| ≤ H*θ⁻¹^2*e*s^((a-1)/2-2*θ) := by
    rw [show ρ*Ne-(1-e)*(ρ*N) = ρ*(Ne-(1-e)*N) by ring,abs_mul,abs_of_nonneg hρ]
    exact ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)).trans_eq (one_mul _)).trans
      (hQ.trans (by gcongr))
  obtain ⟨hOut,hIn⟩ := retained_iif_scalar_rows (B := H) (eta := loss)
    hs hs1 hW hθ hl hloss ha hH he.1 he.2 ell hEll hR (hRatio.trans hBH)
    (hRel.trans (by dsimp [l]; gcongr)) hf' (by simpa only [T,mul_assoc] using hP') hQ'
  rw [← mul_div_assoc ρ f d, ← mul_div_assoc ρ fe de]
  refine ⟨(d2sharp_scalar_quotient hs hW (zero_lt_one.trans_le hH) hR hf').trans (by
      dsimp [A,Z]; gcongr),
    (d2sharp_scalar_quotient hs hW (zero_lt_one.trans_le hH) hRe hfe').trans (by
      dsimp [A,Z]; gcongr),?_,hOut.trans ?_,hIn.trans ?_⟩
  · rw [abs_mul,abs_of_nonneg hρ]
    exact ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg _)).trans_eq (one_mul _)).trans
      (hN.trans (mul_le_mul_of_nonneg_right
        (hBH.trans ((le_self_pow₀ hH (by norm_num : 2 ≠ 0)).trans hH2C)) (by dsimp [A]; positivity)))
  · change Cf*e*(l*A+(l+m)*Z) ≤ _
    gcongr
  · change Cf*e*l*A ≤ _
    gcongr

end CriticalCollapse.Cond.FirstStripD2
