module

public import Mathlib
public import CriticalCollapse.Proofs.Axc3.Algebra

@[expose] public section

namespace CriticalCollapse.Bnc04b

open Real

/-- Graph node BNC09-04: pointwise comparison of
the composed T2<-T3<-T2 kernel with its flat kernel. The intermediate
radius powers cancel before comparison, giving the stronger rho^3 factor. The common positive factor 5 is cancelled.
Here m,M are the lower/upper common-slope bounds (a_*(1-theta),a_*(1+theta)). -/
theorem bnc0904_kernel23_32_compare
    {m M A B rE rM rI fE fM fI : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAM : A ≤ M) (hBM : B ≤ M) (hfE : 0 < fE) (hfM : 0 < fM) (hfI : 0 < fI)
    (hrE : m*fE ≤ rE) (hrM0 : 0 ≤ rM) (hrM : rM ≤ M*fM) (hrI : m*fI ≤ rI) :
    A*B*rM/(4*rE^2*sqrt rE*sqrt rI) ≤
      (M/m)^3*(fM/(4*fE^2*sqrt fE*sqrt fI)) := by
  have hM0 : 0 ≤ M := hm.le.trans hM
  have hrEp : 0 < rE := (mul_pos hm hfE).trans_le hrE
  have hrIp : 0 < rI := (mul_pos hm hfI).trans_le hrI
  have hsE : sqrt m*sqrt fE ≤ sqrt rE := by
    rw [← sqrt_mul hm.le]; exact sqrt_le_sqrt hrE
  have hsI : sqrt m*sqrt fI ≤ sqrt rI := by
    rw [← sqrt_mul hm.le]; exact sqrt_le_sqrt hrI
  have hden : m^3*(4*fE^2*sqrt fE*sqrt fI) ≤ 4*rE^2*sqrt rE*sqrt rI := by
    have hprod : 4*(m*fE)^2*(sqrt m*sqrt fE)*(sqrt m*sqrt fI) ≤
        4*rE^2*sqrt rE*sqrt rI := by gcongr
    have he : 4*(m*fE)^2*(sqrt m*sqrt fE)*(sqrt m*sqrt fI) =
        m^3*(4*fE^2*sqrt fE*sqrt fI) := by
      have hs := sq_sqrt hm.le
      calc
        _ = 4*m^2*fE^2*(sqrt m)^2*sqrt fE*sqrt fI := by ring
        _ = _ := by rw [hs]; ring
    rwa [he] at hprod
  have hnum : A*B*rM ≤ M^3*fM := by
    calc A*B*rM ≤ M*M*(M*fM) := by gcongr
         _ = M^3*fM := by ring
  have hd0 : 0 < m^3*(4*fE^2*sqrt fE*sqrt fI) := by positivity
  calc
    A*B*rM/(4*rE^2*sqrt rE*sqrt rI) ≤
        (M^3*fM)/(m^3*(4*fE^2*sqrt fE*sqrt fI)) := by
      exact div_le_div₀ (by positivity) hnum hd0 hden
    _ = (M/m)^3*(fM/(4*fE^2*sqrt fE*sqrt fI)) := by field_simp

/-- Graph node BNC09-04: pointwise comparison of
the reverse composed T3<-T2<-T3 kernel with its flat kernel. This gives
rho^4=c_theta^2 directly, with no numerical or analytic operator premise.
The common positive factor 5 is cancelled on both sides. -/
theorem bnc0904_kernel32_23_compare
    {m M A B rE rM rI fE fM fI : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAM : A ≤ M) (hBM : B ≤ M) (hfE : 0 < fE) (hfM : 0 < fM) (hfI : 0 ≤ fI)
    (hrE : m*fE ≤ rE) (hrM : m*fM ≤ rM) (hrI0 : 0 ≤ rI) (hrI : rI ≤ M*fI) :
    A*B*rI*sqrt rI/(4*sqrt rE*rM^3) ≤
      (M/m)^4*(fI*sqrt fI/(4*sqrt fE*fM^3)) := by
  have hM0 : 0 < M := hm.trans_le hM
  have hrEp : 0 < rE := (mul_pos hm hfE).trans_le hrE
  have hrMp : 0 < rM := (mul_pos hm hfM).trans_le hrM
  have hsE : sqrt m*sqrt fE ≤ sqrt rE := by
    rw [← sqrt_mul hm.le]; exact sqrt_le_sqrt hrE
  have hsI : sqrt rI ≤ sqrt M*sqrt fI := by
    rw [← sqrt_mul hM0.le]; exact sqrt_le_sqrt hrI
  have hden : (m^3*sqrt m)*(4*sqrt fE*fM^3) ≤ 4*sqrt rE*rM^3 := by
    have hprod : 4*(sqrt m*sqrt fE)*(m*fM)^3 ≤ 4*sqrt rE*rM^3 := by gcongr
    convert hprod using 1
    ring
  have hnum : A*B*rI*sqrt rI ≤ (M^3*sqrt M)*(fI*sqrt fI) := by
    calc
      A*B*rI*sqrt rI ≤ M*M*(M*fI)*(sqrt M*sqrt fI) := by gcongr
      _ = (M^3*sqrt M)*(fI*sqrt fI) := by ring
  have hroot : m*sqrt M ≤ M*sqrt m := by
    apply le_of_sq_le_sq _ (mul_nonneg hM0.le (sqrt_nonneg _))
    rw [mul_pow,mul_pow,sq_sqrt hM0.le,sq_sqrt hm.le]
    nlinarith only [mul_le_mul_of_nonneg_left hM (mul_nonneg hm.le hM0.le)]
  have hconst : M^3*sqrt M ≤ (M/m)^4*(m^3*sqrt m) := by
    have he : (M/m)^4*(m^3*sqrt m) = M^4*sqrt m/m := by field_simp
    rw [he,le_div_iff₀ hm]
    have h := mul_le_mul_of_nonneg_left hroot (show 0 ≤ M^3 by positivity)
    nlinarith only [h]
  have hratio : (M^3*sqrt M)/(m^3*sqrt m) ≤ (M/m)^4 :=
    (div_le_iff₀ (show 0 < m^3*sqrt m by positivity)).mpr hconst
  have hd0 : 0 < (m^3*sqrt m)*(4*sqrt fE*fM^3) := by positivity
  calc
    A*B*rI*sqrt rI/(4*sqrt rE*rM^3) ≤
        ((M^3*sqrt M)*(fI*sqrt fI))/((m^3*sqrt m)*(4*sqrt fE*fM^3)) :=
      div_le_div₀ (by positivity) hnum hd0 hden
    _ = ((M^3*sqrt M)/(m^3*sqrt m))*(fI*sqrt fI/(4*sqrt fE*fM^3)) := by field_simp
    _ ≤ (M/m)^4*(fI*sqrt fI/(4*sqrt fE*fM^3)) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)

/-- Graph node BNC09-04: the first composed
kernel's rho^3 comparison also satisfies the common rho^4 loop bound. -/
theorem bnc0904_ratio_cube_le_fourth {m M : ℝ} (hm : 0 < m) (hM : m ≤ M) :
    (M/m)^3 ≤ (M/m)^4 := by
  have hr : 1 ≤ M/m := (le_div_iff₀ hm).mpr (by simpa only [one_mul] using hM)
  calc (M/m)^3 = (M/m)^3*1 := by ring
       _ ≤ (M/m)^3*(M/m) := mul_le_mul_of_nonneg_left hr (by positivity)
       _ = (M/m)^4 := by ring

/-- Graph node BNC09-04: the common geometric
slope scale cancels, and the quartic kernel comparison factor is exactly
c_theta squared. No sign condition on theta is needed for this identity. -/
theorem bnc0904_common_scale_factor {a theta : ℝ} (ha : a ≠ 0) :
    (a*(1+theta)/(a*(1-theta)))^4 = (((1+theta)/(1-theta))^2)^2 := by
  rw [mul_div_mul_left (1+theta) (1-theta) ha]
  ring

/-- Graph node BNC09-04: the source numerical
threshold is valid using only theta<=0.027. For negative theta the absolute
ratio is at most one; for nonnegative theta the landed threshold applies.
Thus no lower bound on theta is added to the node contract. -/
theorem bnc0904_twoStep_sourceTheta {theta : ℝ} (hθ : theta ≤ 0.027) :
    max (0.367 : ℝ) 0.396 * (((1+theta)/(1-theta))^2)^2 ≤ 1/2 := by
  by_cases h0 : 0 ≤ theta
  · exact (Axc3.bnc0904_twoStep theta h0 hθ).1
  · have hn : theta < 0 := lt_of_not_ge h0
    have hd : 0 < 1-theta := by linarith
    have ha : |(1+theta)/(1-theta)| ≤ 1 := by
      rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hsq : ((1+theta)/(1-theta))^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr ha
    have hfour := pow_le_pow_left₀ (sq_nonneg ((1+theta)/(1-theta))) hsq 2
    norm_num only [one_pow] at hfour
    rw [show max (0.367 : ℝ) 0.396 = 0.396 by norm_num]
    nlinarith

end CriticalCollapse.Bnc04b
