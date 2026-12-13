module

public import CriticalCollapse.Proofs.RrChainB.CurveData
public import CriticalCollapse.Proofs.GarfExact.Exact
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- Graph node RR-64-A (A5), RR-64A-CLOSE §2.1.
The exact Garfinkle log-gamma and the log-gamma error imply the
simplified curve log-gamma formula at its source weight. -/
theorem rr64A_curveLogGamma {c K U A g : ℝ}
    (hx : 3/4 ≤ c^2) (hx1 : c^2 ≤ 1) (hK : 0 < K)
    (hU : 0 < U) (hU1 : U ≤ 1) :
    let x := c^2
    let Y := K*U^(x+2)
    let s := Real.sqrt (Y/U)
    let α := x*(x+1)
    |Real.log g-Real.log (GarfExact.gamma c (-U,-Y))| ≤ A*U^(2-α) →
      |Real.log g-(Real.log 2-2*x*Real.log (4*s))| ≤
        (A+4*Real.sqrt K)*U^(2-α) := by
  intro x Y s α hError
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hY hU)
  have hSqrt : s = Real.sqrt K*U^((x+1)/2) := by
    have hRatio : Y/U = K*U^(x+1) := by
      dsimp only [Y]
      rw [show x+2 = x+1+1 by ring,Real.rpow_add hU,Real.rpow_one]
      field_simp
    dsimp only [s]
    rw [hRatio,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (U^(x+1)),← Real.rpow_mul hU.le]
    congr 1
    ring
  have hsBound : s ≤ Real.sqrt K*U^(2-α) := by
    rw [hSqrt]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1
      (by dsimp only [α,x]; linarith only [(rr64A_curveMargins hx hx1).1])
  have ha : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hbEq : Real.sqrt Y = Real.sqrt U*s := by
    dsimp only [s]
    rw [← Real.sqrt_mul hU.le]
    congr 1
    field_simp
  have hbase : GarfExact.base (-U,-Y) = (1+s)^2/(4*s) := by
    simp only [GarfExact.base,GarfExact.a,GarfExact.b,neg_neg,hbEq]
    field_simp [ha.ne',hs.ne']
    <;> ring
  have hlog : Real.log (GarfExact.gamma c (-U,-Y)) =
      Real.log 2-2*x*Real.log (4*s)+4*x*Real.log (1+s) := by
    rw [GarfExact.gamma,GarfExact.lapse,Real.log_mul (by norm_num)
      (Real.exp_pos _).ne',Real.log_exp,GarfExact.logLapse,hbase,
      Real.log_div (by positivity) (by positivity),Real.log_pow]
    dsimp only [x]
    ring
  have hlog0 : 0 ≤ Real.log (1+s) := Real.log_nonneg (by linarith only [hs])
  have hlogUpper : Real.log (1+s) ≤ s := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+s by positivity)
    linarith only [h]
  have hx0 : 0 ≤ x := sq_nonneg c
  have hCorrection : |4*x*Real.log (1+s)| ≤ 4*Real.sqrt K*U^(2-α) := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (4:ℝ)*1*s := by gcongr
      _ ≤ _ := by
        rw [mul_one,mul_assoc]
        exact mul_le_mul_of_nonneg_left hsBound (by norm_num)
  calc
    _ = |(Real.log g-Real.log (GarfExact.gamma c (-U,-Y))) +
          4*x*Real.log (1+s)| := by rw [hlog]; ring_nf
    _ ≤ |Real.log g-Real.log (GarfExact.gamma c (-U,-Y))| +
          |4*x*Real.log (1+s)| := abs_add_le _ _
    _ ≤ _ := by linarith only [hError,hCorrection]

/-- Graph node RR-64-A (A6), RR-64A-CLOSE §2.1.
The source choice of curve coefficient gives the exact leading gamma.
The log error gives a relative, uniform gamma error at the same weight. -/
theorem rr64A_curveGamma {x L U B g : ℝ}
    (hx : 0 < x) (hL : L < 0) (hU : 0 < U) (hU1 : U ≤ 1)
    (hx1 : x ≤ 1) (hB : 0 ≤ B) (hg : 0 < g) :
    let K := (4:ℝ)^(-2-1/(2*x))*|L|^(1/x)
    let s := Real.sqrt K*U^((x+1)/2)
    let α := x*(x+1)
    |Real.log g-(Real.log 2-2*x*Real.log (4*s))| ≤ B*U^(2-α) →
      |g/((4/|L|)*U^(-α))-1| ≤ Real.exp B*B*U^(2-α) := by
  intro K s α hError
  have hAbsL : 0 < |L| := abs_pos.mpr hL.ne
  have hK : 0 < K := by dsimp only [K]; positivity
  have hs : 0 < s := by dsimp only [s]; positivity
  let G := (4/|L|)*U^(-α)
  have hG : 0 < G := by dsimp only [G]; positivity
  have hlogK : Real.log K = (-2-1/(2*x))*Real.log 4+(1/x)*Real.log |L| := by
    dsimp only [K]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by norm_num),Real.log_rpow hAbsL]
  have hlogS : Real.log s = (1/2)*Real.log K+((x+1)/2)*Real.log U := by
    dsimp only [s]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_sqrt hK.le,Real.log_rpow hU]
    ring
  have hlog2 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have hlog : Real.log 2-2*x*Real.log (4*s) = Real.log G := by
    rw [Real.log_mul (by norm_num) hs.ne',hlogS,hlogK]
    dsimp only [G,α]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by norm_num) hAbsL.ne',
      Real.log_rpow hU,hlog2]
    field_simp [hx.ne']
    <;> ring
  let E := Real.log g-Real.log G
  have hE : |E| ≤ B*U^(2-α) := by simpa only [E,hlog] using hError
  have hα : 0 ≤ 2-α := by
    dsimp only [α]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ x+2 by positivity)]
  have hEB : |E| ≤ B := hE.trans (mul_le_of_le_one_right hB
    (Real.rpow_le_one hU.le hU1 hα))
  have hExp : Real.exp E = g/G := by
    dsimp only [E]
    rw [Real.exp_sub,Real.exp_log hg,Real.exp_log hG]
  rw [← hExp]
  exact (Rrx294.rrP_exp_sub_one hEB).trans (by
    have h := mul_le_mul_of_nonneg_left hE (Real.exp_nonneg B)
    simpa only [mul_assoc] using h)

end CriticalCollapse.RrChainB
