module

public import CriticalCollapse.Proofs.AxcK.LemmaK

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Real
open AxcK

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.278): the logarithm of
 the coefficient ratio is at most `8κ/3` on the full source interval. -/
theorem gtAxc_logRho_le {κ : ℝ} (hκ : 0 ≤ κ) (hhalf : κ ≤ 1 / 2) :
    Real.log (axcRho κ) ≤ 8 * κ / 3 := by
  have habs : |κ| < 1 := by rw [abs_of_nonneg hκ]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hsq : |κ ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg κ)]; nlinarith
  have hg := (hasSum_geometric_of_abs_lt_one hsq).mul_left (2 * κ)
  have hb : Real.log (1 + κ) - Real.log (1 - κ) ≤
      2 * κ * (1 - κ ^ 2)⁻¹ := by
    apply hasSum_le _ hs hg
    intro n
    have hn : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hn' : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi : 1 / (2 * (n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 hn'
    have hp : κ ^ (2 * n + 1) = κ * (κ ^ 2) ^ n := by ring
    rw [hp]
    nlinarith [mul_nonneg hκ (pow_nonneg (sq_nonneg κ) n)]
  have hd : 0 < 1 - κ ^ 2 := by nlinarith
  have hf : 2 * κ * (1 - κ ^ 2)⁻¹ ≤ 8 * κ / 3 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hκ (show 0 ≤ 1 / 4 - κ ^ 2 by nlinarith)]
  rw [axcRho, Real.log_div (by linarith) (by linarith)]
  exact hb.trans hf

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K4), L.266-L.278):
the exponential estimate holds on the entire interval `[0,1/2]`. -/
theorem gtAxc_lambda_exp_bound {κ : ℝ} (hκ : 0 ≤ κ) (hhalf : κ ≤ 1 / 2) :
    axcLambda κ ≤ Real.exp (20 * κ / 3) * (Real.pi / 2 - 1 + 4 * κ / 3) := by
  have hd : 0 < 1 - κ := by linarith
  have hr : 0 < axcRho κ := div_pos (by linarith) hd
  have hrExp : axcRho κ ≤ Real.exp (8 * κ / 3) :=
    (Real.log_le_iff_le_exp hr).1 (gtAxc_logRho_le hκ hhalf)
  have hs : Real.sqrt (axcRho κ) ≤ Real.exp (4 * κ / 3) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    convert hrExp using 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpow : axcRho κ ^ 2 ≤ Real.exp (16 * κ / 3) := by
    calc
      axcRho κ ^ 2 ≤ Real.exp (8 * κ / 3) ^ 2 := pow_le_pow_left₀ hr.le hrExp 2
      _ = Real.exp (16 * κ / 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have htail : Real.exp (4 * κ / 3) - 1 ≤
      (4 * κ / 3) * Real.exp (4 * κ / 3) := by
    have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (4 * κ / 3))
      (Real.exp_pos (4 * κ / 3)).le
    rw [← Real.exp_add] at h
    norm_num at h
    nlinarith
  have hC : 0 ≤ Real.pi / 2 - 1 := by linarith [Real.one_le_pi_div_two]
  have hr1 : 1 ≤ axcRho κ := by
    apply (le_div_iff₀ hd).2
    linarith
  have hs1 : 1 ≤ Real.sqrt (axcRho κ) := by
    simpa using Real.sqrt_le_sqrt hr1
  have hm : axcRho κ ^ 2 * Real.sqrt (axcRho κ) ≤ Real.exp (20 * κ / 3) := by
    calc
      axcRho κ ^ 2 * Real.sqrt (axcRho κ) ≤
          Real.exp (16 * κ / 3) * Real.exp (4 * κ / 3) :=
        mul_le_mul hpow hs (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (20 * κ / 3) := by rw [← Real.exp_add]; congr 1; ring
  have ht : axcRho κ ^ 2 * (Real.sqrt (axcRho κ) - 1) ≤
      Real.exp (20 * κ / 3) * (4 * κ / 3) := by
    calc
      axcRho κ ^ 2 * (Real.sqrt (axcRho κ) - 1) ≤
          Real.exp (16 * κ / 3) * ((4 * κ / 3) * Real.exp (4 * κ / 3)) :=
        mul_le_mul hpow (by linarith) (by linarith) (Real.exp_pos _).le
      _ = Real.exp (20 * κ / 3) * (4 * κ / 3) := by
        have he : Real.exp (16 * κ / 3) * Real.exp (4 * κ / 3) =
            Real.exp (20 * κ / 3) := by rw [← Real.exp_add]; congr 1; ring
        linear_combination (4 * κ / 3) * he
  have hmC := mul_le_mul_of_nonneg_right hm hC
  unfold axcLambda
  nlinarith

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K4), L.266):
the two-step factor is increasing on the full source interval. -/
theorem gtAxc_lambda_mono {κ₁ κ₂ : ℝ} (h₁ : 0 ≤ κ₁)
    (h₂ : κ₁ ≤ κ₂) (h₃ : κ₂ ≤ 1 / 2) : axcLambda κ₁ ≤ axcLambda κ₂ := by
  have hd₁ : 0 < 1 - κ₁ := by linarith
  have hd₂ : 0 < 1 - κ₂ := by linarith
  have hr₁ : 1 ≤ axcRho κ₁ := by
    apply (le_div_iff₀ hd₁).2
    linarith
  have hrmono : axcRho κ₁ ≤ axcRho κ₂ := by
    apply (div_le_div_iff₀ hd₁ hd₂).2
    nlinarith
  have hs₁ : 1 ≤ Real.sqrt (axcRho κ₁) := by simpa using Real.sqrt_le_sqrt hr₁
  have hs := Real.sqrt_le_sqrt hrmono
  have hp : axcRho κ₁ ^ 2 ≤ axcRho κ₂ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hrmono 2
  have hc : 0 ≤ Real.sqrt (axcRho κ₁) * (Real.pi / 2) - 1 := by
    nlinarith [Real.one_le_pi_div_two]
  exact mul_le_mul hp (by nlinarith [Real.pi_pos]) hc (by positivity)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K4), L.277): the
improper integral used in (K2), reused from the landed flat-constant proof. -/
theorem gtAxc_kernel_integral :
    ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt (1 + t) - Real.sqrt t) / (2 * (1 + t)) =
      Real.pi / 2 - 1 := Geom2.gtAxc_contractionConstant

end CriticalCollapse.AxcK3Verified
