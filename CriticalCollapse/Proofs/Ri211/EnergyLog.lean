module

public import CriticalCollapse.Proofs.Ri211.GammaLog

@[expose] public section
namespace CriticalCollapse.Ri211
open Set

/-- Graph node RIA-ES: the exact exponent
identity and all margins used by the supremum proof, uniformly for 3/4<=d<1. -/
theorem riaEs_exponent_margins {d : ℝ} (hd : 3/4 ≤ d) (hd1 : d < 1) :
    let δ := (1-d)*(3+2*d)/2
    0 < δ ∧ 7/16 ≤ 1-δ ∧ d-1/2 ≥ 1/4 ∧ 2*d-1 ≥ 1/2 ∧
      1-(d+1)*(d-1/2) = δ ∧ 2*δ = 3-d-2*d^2 := by
  intro δ
  have hpos := mul_pos (show 0 < 1-d by linarith) (show 0 < 3+2*d by linarith)
  have hmargin := mul_nonneg (show 0 ≤ d-3/4 by linarith) (show 0 ≤ d+5/4 by linarith)
  dsimp [δ]
  refine ⟨by linarith,by nlinarith only [hmargin],by linarith,by linarith,by ring,by ring⟩

/-- Graph node RIA-ES: the exact elementary logarithmic
maximum used in L_K. The constant is independent of the point and all fields. -/
theorem riaEs_log_max {U β : ℝ} (hU : 0 < U) (hU1 : U ≤ 1) (hβ : 7/16 ≤ β) :
    U^(2*β)*(2*(-Real.log U)) ≤ 16/(7*Real.exp 1) := by
  have hlog : Real.log U ≤ 0 := Real.log_nonpos hU.le hU1
  have hneg : 0 ≤ -Real.log U := neg_nonneg.mpr hlog
  have hn : 0 ≤ U^(2*β)*(2*(-Real.log U)) := by positivity
  have hh := Real.mul_exp_neg_le_exp_neg_one (2*β*(-Real.log U))
  have he : Real.exp (-(2*β*(-Real.log U))) = U^(2*β) := by
    rw [Real.rpow_def_of_pos hU]
    congr 1
    ring
  rw [he,Real.exp_neg] at hh
  have hm := mul_le_mul_of_nonneg_right hβ hn
  have hexp : 0 < Real.exp 1 := Real.exp_pos _
  have hh' : β*(U^(2*β)*(2*(-Real.log U))) ≤ (Real.exp 1)⁻¹ := by
    convert hh using 1; ring
  have hs : (7/16)*(U^(2*β)*(2*(-Real.log U))) ≤ (Real.exp 1)⁻¹ := hm.trans hh'
  apply (le_div_iff₀ (show 0 < 7*Real.exp 1 by positivity)).2
  have hmul := mul_le_mul_of_nonneg_right hs hexp.le
  rw [inv_mul_cancel₀ hexp.ne'] at hmul
  nlinarith only [hmul]

/-- Graph node RIA-ES: the precise logarithmic Schwarz
weight is bounded by the source L_K=sqrt(log^+(1/K))+sqrt(16/(7e)). -/
theorem riaEs_log_weight {K U V d β : ℝ} (hK : 0 < K) (hU : 0 < U) (hV : 0 < V)
    (hVU : V ≤ U) (hU1 : U ≤ 1) (hd : d ≤ 1) (hβ : 7/16 ≤ β)
    (hbound : K*U^(d+2) ≤ V) :
    U^β*Real.sqrt (Real.log (U/V)) ≤
      Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1)) := by
  let A := max 0 (Real.log (1/K))
  let B := 16/(7*Real.exp 1)
  have hA : 0 ≤ A := le_max_left _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlogU : Real.log U ≤ 0 := Real.log_nonpos hU.le hU1
  have hlogX : 0 ≤ Real.log (U/V) := Real.log_nonneg ((one_le_div hV).2 hVU)
  have hlogB := Real.log_le_log (mul_pos hK (Real.rpow_pos_of_pos hU _)) hbound
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne',Real.log_rpow hU] at hlogB
  have hlogK : -Real.log K ≤ A := by
    have hh := le_max_right (0:ℝ) (Real.log (1/K))
    simpa only [A,one_div,Real.log_inv] using hh
  have hlog : Real.log (U/V) ≤ A+2*(-Real.log U) := by
    rw [Real.log_div hU.ne' hV.ne']
    have hm := mul_nonneg (show 0 ≤ 1-d by linarith) (show 0 ≤ -Real.log U by linarith)
    nlinarith only [hlogB,hlogK,hm]
  have hpow : U^(2*β) ≤ 1 := Real.rpow_le_one hU.le hU1 (by linarith)
  have hpow0 : 0 ≤ U^(2*β) := Real.rpow_nonneg hU.le _
  have hm := mul_le_mul_of_nonneg_left hlog hpow0
  have hmA := mul_le_mul_of_nonneg_right hpow hA
  have hmax := riaEs_log_max hU hU1 hβ
  have hsq : (U^β*Real.sqrt (Real.log (U/V)))^2 ≤ A+B := by
    have he : (U^β)^2 = U^(2*β) := by
      rw [← Real.rpow_two,← Real.rpow_mul hU.le]
      congr 1
      ring
    rw [mul_pow,he,Real.sq_sqrt hlogX]
    dsimp [B]
    nlinarith only [hm,hmA,hmax]
  have hsA := Real.sq_sqrt hA
  have hsB := Real.sq_sqrt hB
  have hcross := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
  have hpos : 0 ≤ U^β*Real.sqrt (Real.log (U/V)) := by positivity
  have hsum : 0 ≤ Real.sqrt A+Real.sqrt B := by positivity
  change U^β*Real.sqrt (Real.log (U/V)) ≤ Real.sqrt A+Real.sqrt B
  nlinarith only [hsq,hsA,hsB,hcross,hpos,hsum]

end CriticalCollapse.Ri211
