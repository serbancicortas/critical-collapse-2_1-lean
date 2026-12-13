module

public import CriticalCollapse.Proofs.Riabc272.Constants

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set

/-- Graph node RIA-BC, logarithmic Schwarz weight: a coarse factor-two version of the source L'_K bound, leaving
room supplied by (c6) in the scalar remainder. -/
theorem riaBc_log_weight {d K U V : ℝ} (hd : 3/4 ≤ d) (hd1 : d < 1)
    (hK : 0 < K) (hU : 0 < U) (hV : 0 < V) (hU1 : U ≤ 1) (hVU : V ≤ U)
    (hbound : K*U^(d+2) ≤ V) :
    U^(d*(d+1)-1)*Real.sqrt (Real.log (U/V)) ≤ 2*gammaLogConstant K := by
  let b := d*(d+1)-1
  let L := max 0 (Real.log (1/K))
  let W := U^b
  have hb : 5/16 ≤ b := by
    dsimp [b]
    nlinarith [sq_nonneg (d-3/4)]
  have hbp : 0 < b := by linarith
  have hL : 0 ≤ L := le_max_left _ _
  have hW : 0 ≤ W := Real.rpow_nonneg hU.le _
  have hW1 : W ≤ 1 := Real.rpow_le_one hU.le hU1 hbp.le
  have hlog : 0 ≤ Real.log (U/V) := Real.log_nonneg ((one_le_div hV).2 hVU)
  have hlogU : 0 ≤ Real.log (1/U) := Real.log_nonneg ((one_le_div hU).2 hU1)
  have hlogB := Real.log_le_log (mul_pos hK (Real.rpow_pos_of_pos hU _)) hbound
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne',Real.log_rpow hU] at hlogB
  have hlogX : Real.log (U/V) ≤ L+2*Real.log (1/U) := by
    rw [Real.log_div hU.ne' hV.ne']
    have hLK : Real.log (1/K) ≤ L := le_max_right _ _
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) hK.ne',Real.log_one,zero_sub] at hLK
    have hLU : Real.log (1/U) = -Real.log U := by rw [one_div,Real.log_inv]
    rw [hLU] at hlogU ⊢
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-d) hlogU]
  have hpw := Real.log_le_rpow_div (by positivity : 0 ≤ 1/U) (show 0 < 2*b by positivity)
  have hW2 : W^2 = U^(2*b) := by
    dsimp [W]
    rw [← Real.rpow_two,← Real.rpow_mul hU.le]
    congr 1
    ring
  have hinv : W^2*(1/U)^(2*b) = 1 := by
    rw [hW2,one_div,Real.inv_rpow hU.le,mul_inv_cancel₀ (Real.rpow_pos_of_pos hU _).ne']
  have hweight : W^2*Real.log (1/U) ≤ 8/5 := by
    have hh := mul_le_mul_of_nonneg_left hpw (sq_nonneg W)
    have hE : W^2*((1/U)^(2*b)/(2*b)) = 1/(2*b) := by rw [← mul_div_assoc,hinv]
    rw [hE] at hh
    exact hh.trans ((div_le_iff₀ (by positivity : 0 < 2*b)).2 (by linarith))
  have hweighted : W^2*Real.log (U/V) ≤ L+4 := by
    have hh := mul_le_mul_of_nonneg_left hlogX (sq_nonneg W)
    have hWL : W^2*L ≤ L := by nlinarith [mul_nonneg hL (by nlinarith : 0 ≤ 1-W^2)]
    nlinarith only [hh,hweight,hWL]
  have hsqrt : W*Real.sqrt (Real.log (U/V)) ≤ Real.sqrt L+2 := by
    have hlogS := Real.sq_sqrt hlog
    have hLS := Real.sq_sqrt hL
    have hWsq : (W*Real.sqrt (Real.log (U/V)))^2 = W^2*Real.log (U/V) := by
      rw [mul_pow,hlogS]
    have hA : 0 ≤ W*Real.sqrt (Real.log (U/V)) := by positivity
    have hB : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
    nlinarith only [hweighted,hWsq,hLS,hA,hB]
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hbase : 1 ≤ 16/(5*Real.exp 1) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hs : 1 ≤ Real.sqrt (16/(5*Real.exp 1)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hbase
  change W*Real.sqrt (Real.log (U/V)) ≤ _
  unfold gammaLogConstant
  change W*Real.sqrt (Real.log (U/V)) ≤ 2*(Real.sqrt L+Real.sqrt (16/(5*Real.exp 1)))
  nlinarith [Real.sqrt_nonneg L]

/-- Graph node RIA-BC, numerical margin in C_E: the source energy constant is at least 64. -/
theorem riaBc_energyConstant_lower (Λ d K : ℝ) (hK : 0 < K) :
    64 ≤ energyConstant Λ d K := by
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hbase : 1/4 ≤ 16/(7*Real.exp 1) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hs : 1/2 ≤ Real.sqrt (16/(7*Real.exp 1)) := by
    have hh := Real.sqrt_le_sqrt hbase
    norm_num at hh ⊢
    exact hh
  have hL : 1/2 ≤ energyLogConstant K := by
    unfold energyLogConstant
    linarith [Real.sqrt_nonneg (max 0 (Real.log (1/K)))]
  have hr : 1 ≤ radiusConstant Λ d := le_max_left _ _
  have hpow : 0 ≤ K^(1/2-d) := Real.rpow_nonneg hK.le _
  have hsum : 4 ≤ 20*K^(1/2-d)+8*energyLogConstant K := by linarith
  have hsum2 : 16 ≤ (20*K^(1/2-d)+8*energyLogConstant K)^2 := by nlinarith
  have hr2 : 1 ≤ (radiusConstant Λ d)^2 := by nlinarith
  unfold energyConstant
  nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (sub_nonneg.mpr hsum2)]

end CriticalCollapse.Riabc272
