module

public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.Rrx294.LogPower
public import CriticalCollapse.Proofs.GarfExact.Exact
public import CriticalCollapse.Proofs.RrChainB.CurveData

@[expose] public section

namespace CriticalCollapse.Prio12

open Set NCData Rrx294 RrChainA

/-- RR-64-A (A6), RR-64A-CLOSE §2.1. The similarity curve at the
perturbed real parameter has the exact leading coefficient of the
approximate lapse quotient. -/
theorem rr64A_curveGammaNormalization {c Λ eps u : ℝ} (hΛ : Λ < 0)
    (hc : cEps c eps ≠ 0) (hu : u < 0) :
    let x := (cEps c eps)^2
    let U := |u|
    let Y := |vCurveEps c Λ eps u|
    Real.log (4/|Λ| * U^(-(x*(x+1)))) =
      Real.log 2 - 2*x*Real.log (4*Real.sqrt (Y/U)) := by
  intro x U Y
  have hx : 0 < x := sq_pos_of_ne_zero hc
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < curveCoeffEps c Λ eps := rrP_curveCoefficient_pos hΛ
  have hEq : Y = curveCoeffEps c Λ eps * U^(x+2) := by
    dsimp only [Y,U,x]
    rw [rrP_curveFormula hc,abs_neg,abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hU _))]
  have hY : 0 < Y := hEq.symm ▸ mul_pos hK (Real.rpow_pos_of_pos hU _)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  rw [Real.log_mul (div_ne_zero (by norm_num) hL.ne') (Real.rpow_pos_of_pos hU _).ne',
    Real.log_div (by norm_num) hL.ne', Real.log_rpow hU,
    Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (div_pos hY hU)).ne',
    Real.log_sqrt (div_pos hY hU).le, Real.log_div hY.ne' hU.ne', hEq,
    Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne', Real.log_rpow hU]
  have hlogK : Real.log (curveCoeffEps c Λ eps) =
      (-2-1/(2*x))*Real.log 4 + (1/x)*Real.log |Λ| := by
    change Real.log ((4:ℝ)^(-2-1/(2*x))*|Λ|^(1/x)) = _
    have h₄ : (0:ℝ) < 4 := by norm_num
    rw [Real.log_mul (Real.rpow_pos_of_pos h₄ _).ne'
      (Real.rpow_pos_of_pos hL _).ne', Real.log_rpow h₄, Real.log_rpow hL]
  rw [hlogK,hlog4]
  field_simp [hx.ne']
  ring

/-- RR-64-A (A6) and (B1), RR-64A-CLOSE §§2.1–2.2. The actual
logarithmic curve error gives the relative error and both equivalent
initial absolute-error weights with constants independent of the point. -/
theorem rr64A_curveGammaInitial {c Λ eps u G C : ℝ} (hΛ : Λ < 0)
    (hc : cEps c eps ≠ 0) (hu : u < 0) (hU1 : |u| ≤ 1) (hG : 0 < G) (hC : 0 ≤ C) :
    let x := (cEps c eps)^2
    let α := x*(x+1)
    let U := |u|
    let Y := |vCurveEps c Λ eps u|
    let Ga := 4/|Λ| * U^(-α)
    α ≤ 2 →
    |Real.log G-(Real.log 2-2*x*Real.log (4*Real.sqrt (Y/U)))| ≤ C*U^(2-α) →
    |G/Ga-1| ≤ (Real.exp C*C)*U^(2-α) ∧
    |G-Ga| ≤ ((4/|Λ|)*(Real.exp C*C))*U^(2-2*α) ∧
    |G-Ga| ≤ ((4/|Λ|)*(Real.exp C*C)*(curveCoeffEps c Λ eps)^x)*
      (U^(x+2-α)*Y^(-x)) := by
  intro x α U Y Ga hα hLog
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < curveCoeffEps c Λ eps := rrP_curveCoefficient_pos hΛ
  have hGa : 0 < Ga := mul_pos (div_pos (by norm_num) hL) (Real.rpow_pos_of_pos hU _)
  have hEq : Y = curveCoeffEps c Λ eps * U^(x+2) := by
    dsimp only [Y,U,x]
    rw [rrP_curveFormula hc,abs_neg,abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hU _))]
  have hlog : |Real.log (G/Ga)| ≤ C*U^(2-α) := by
    rw [Real.log_div hG.ne' hGa.ne', rr64A_curveGammaNormalization hΛ hc hu]
    exact hLog
  have hsmall : |Real.log (G/Ga)| ≤ C := hlog.trans (by
    have hpow := Real.rpow_le_rpow hU.le hU1 (sub_nonneg.mpr hα)
    simpa only [Real.one_rpow,mul_one] using mul_le_mul_of_nonneg_left hpow hC)
  have hrel := rrP_exp_sub_one hsmall
  rw [Real.exp_log (div_pos hG hGa)] at hrel
  have hrel' : |G/Ga-1| ≤ (Real.exp C*C)*U^(2-α) := by
    calc
      _ ≤ Real.exp C*(C*U^(2-α)) :=
        hrel.trans (mul_le_mul_of_nonneg_left hlog (Real.exp_pos C).le)
      _ = _ := by ring
  have hshift : |G-Ga| = Ga*|G/Ga-1| := by
    have hfactor : G-Ga = Ga*(G/Ga-1) := by field_simp [hGa.ne']
    calc
      |G-Ga| = |Ga*(G/Ga-1)| := congrArg abs hfactor
      _ = _ := by rw [abs_mul,abs_of_pos hGa]
  have habs : |G-Ga| ≤ ((4/|Λ|)*(Real.exp C*C))*U^(2-2*α) := by
    calc
      _ = Ga*|G/Ga-1| := hshift
      _ ≤ Ga*((Real.exp C*C)*U^(2-α)) := mul_le_mul_of_nonneg_left hrel' hGa.le
      _ = ((4/|Λ|)*(Real.exp C*C))*(U^(-α)*U^(2-α)) := by dsimp only [Ga]; ring
      _ = _ := by rw [← Real.rpow_add hU]; congr 2; ring
  have hWeight : (curveCoeffEps c Λ eps)^x*(U^(x+2-α)*Y^(-x)) = U^(2-2*α) := by
    rw [hEq,Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le]
    calc
      _ = ((curveCoeffEps c Λ eps)^x*(curveCoeffEps c Λ eps)^(-x))*
          (U^(x+2-α)*U^((x+2)*(-x))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hK,add_neg_cancel,Real.rpow_zero,one_mul,← Real.rpow_add hU]
        congr 1
        change x+2-x*(x+1)+(x+2)*(-x) = 2-2*(x*(x+1))
        ring
  refine ⟨hrel',habs,habs.trans_eq ?_⟩
  rw [← hWeight]
  ring

/-- RR-64-A (A5), RR-64A-CLOSE §2.1. The Region I log-gamma error at
the matching curve transfers to the exact leading log profile. The
coefficient uses a uniform upper bound for the similarity curve. -/
theorem rr64A_curveGammaLog {c Λ eps u G C Kmax : ℝ} (hΛ : Λ < 0)
    (hu : u < 0) (hU1 : |u| ≤ 1)
    (hKmax : curveCoeffEps c Λ eps ≤ Kmax) :
    let ce := cEps c eps
    let x := ce^2
    let α := x*(x+1)
    let U := |u|
    let v := vCurveEps c Λ eps u
    let Y := |v|
    (3/4 : ℝ) ≤ x → x ≤ 1 →
    |Real.log G-Real.log (GarfExact.gamma ce (u,v))| ≤ C*U^(2-α) →
    |Real.log G-(Real.log 2-2*x*Real.log (4*Real.sqrt (Y/U)))| ≤
      (C+4*Real.sqrt Kmax)*U^(2-α) := by
  intro ce x α U v Y hx0 hx1 hErr
  have hx : 0 < x := by linarith only [hx0]
  have hce : ce ≠ 0 := sq_pos_iff.mp hx
  have hU : 0 < U := abs_pos.mpr hu.ne
  let K := curveCoeffEps c Λ eps
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hv : v < 0 := vCurveEps_neg c Λ eps u hΛ hce hu
  have hY : 0 < Y := abs_pos.mpr hv.ne
  have hYpow : Y = K*U^(x+2) := by
    dsimp only [Y,v,K,U,x,ce]
    rw [rrP_curveFormula hce,abs_neg,abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hU _))]
  let s := Real.sqrt (Y/U)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hY hU)
  have hsRatio : s = Real.sqrt Y / Real.sqrt U := Real.sqrt_div hY.le U
  have hsEq : s = Real.sqrt K*U^((x+1)/2) := by
    have hRatio : Y/U = K*U^(x+1) := by
      rw [hYpow,show x+2=x+1+1 by ring,Real.rpow_add_one hU.ne']
      field_simp [hU.ne']
    dsimp only [s]
    rw [hRatio,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (U^(x+1)),
      ← Real.rpow_mul hU.le]
    congr 2
    ring
  have hsBound : s ≤ Real.sqrt Kmax*U^(2-α) := by
    have hm := (RrChainB.rr64A_curveMargins hx0 hx1).1
    rw [hsEq]
    exact mul_le_mul (Real.sqrt_le_sqrt hKmax)
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by dsimp only [α]; linarith only [hm]))
      (Real.rpow_nonneg hU.le _) (Real.sqrt_nonneg _)
  have hGbase : GarfExact.base (u,v) = (1+s)^2/(4*s) := by
    unfold GarfExact.base GarfExact.a GarfExact.b
    change (Real.sqrt (-u)+Real.sqrt (-v))^2/(4*Real.sqrt (-u)*Real.sqrt (-v)) = _
    rw [← abs_of_neg hu,← abs_of_neg hv]
    change (Real.sqrt U+Real.sqrt Y)^2/(4*Real.sqrt U*Real.sqrt Y) = _
    rw [hsRatio]
    field_simp [(Real.sqrt_pos.mpr hU).ne',(Real.sqrt_pos.mpr hY).ne']
  have hGlog : Real.log (GarfExact.gamma ce (u,v)) =
      Real.log 2-2*x*Real.log (4*s)+4*x*Real.log (1+s) := by
    unfold GarfExact.gamma GarfExact.lapse GarfExact.logLapse
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,hGbase,
      Real.log_div (by positivity) (by positivity),Real.log_pow]
    change Real.log 2 + 2*x*(_-_) = _
    push_cast
    ring
  have hlogNonneg : 0 ≤ Real.log (1+s) := Real.log_nonneg (by linarith only [hs])
  have hlogBound : Real.log (1+s) ≤ s := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+s by positivity)
    linarith only [h]
  have hLoss : |4*x*Real.log (1+s)| ≤ 4*Real.sqrt Kmax*U^(2-α) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hlogNonneg)]
    calc
      _ ≤ (4*x)*s := mul_le_mul_of_nonneg_left hlogBound (by positivity)
      _ ≤ 4*s := mul_le_mul_of_nonneg_right (by linarith only [hx1]) hs.le
      _ ≤ 4*(Real.sqrt Kmax*U^(2-α)) := mul_le_mul_of_nonneg_left hsBound (by norm_num)
      _ = _ := by ring
  change |Real.log G-(Real.log 2-2*x*Real.log (4*s))| ≤ _
  rw [show Real.log G-(Real.log 2-2*x*Real.log (4*s)) =
    (Real.log G-Real.log (GarfExact.gamma ce (u,v)))+4*x*Real.log (1+s) by rw [hGlog]; ring]
  exact (abs_add_le _ _).trans (by linarith only [hErr,hLoss])

end CriticalCollapse.Prio12
