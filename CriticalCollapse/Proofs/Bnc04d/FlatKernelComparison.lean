module

public import CriticalCollapse.Proofs.Bnc04d.GeometricRows
public import CriticalCollapse.Proofs.Bnc04b.KernelComparison

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Real Bnc04b

/-- Graph node BNC09-04: the half-integer
weights in the actual kernels have these exact elementary square-root forms. -/
theorem bnc0904_half_powers {r : ℝ} (hr : 0 ≤ r) :
    r^(5/2:ℝ)=r^2*sqrt r ∧ r^(3/2:ℝ)=r*sqrt r ∧ r^(-(1/2):ℝ)=(sqrt r)⁻¹ := by
  refine ⟨?_,?_,?_⟩
  · rw [show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add' hr (by norm_num),Real.rpow_two,← Real.sqrt_eq_rpow]
  · rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add' hr (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]
  · rw [Real.rpow_neg hr,← Real.sqrt_eq_rpow]

/-- Graph node BNC09-04: a one-step T2<-T3
kernel is bounded by rho cubed times its flat kernel. Combined with the
reverse row's rho factor, this gives the required common rho^4=c_theta^2. -/
theorem bnc0904_kernel23_flat {m M A rE rI fE fI : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (_hA : 0 ≤ A) (hAM : A ≤ M)
    (hfE : 0 < fE) (hfI : 0 ≤ fI)
    (hrE : m*fE ≤ rE) (hrI0 : 0 ≤ rI) (hrI : rI ≤ M*fI) :
    A*rI*sqrt rI/(2*rE^2*sqrt rE) ≤
      (M/m)^3*(fI*sqrt fI/(2*fE^2*sqrt fE)) := by
  have hMp : 0 < M := hm.trans_le hM
  have hrEp : 0 < rE := (mul_pos hm hfE).trans_le hrE
  have hsE : sqrt m*sqrt fE ≤ sqrt rE := by
    rw [← sqrt_mul hm.le]
    exact sqrt_le_sqrt hrE
  have hsI : sqrt rI ≤ sqrt M*sqrt fI := by
    rw [← sqrt_mul hMp.le]
    exact sqrt_le_sqrt hrI
  have hroot : m*sqrt M ≤ M*sqrt m := by
    apply le_of_sq_le_sq _ (mul_nonneg hMp.le (sqrt_nonneg _))
    rw [mul_pow,mul_pow,sq_sqrt hMp.le,sq_sqrt hm.le]
    nlinarith only [mul_le_mul_of_nonneg_left hM (mul_nonneg hm.le hMp.le)]
  have hnum : A*rI*sqrt rI ≤ (M^2*sqrt M)*(fI*sqrt fI) := by
    calc
      _ ≤ M*(M*fI)*(sqrt M*sqrt fI) := by gcongr
      _ = _ := by ring
  have hden : (m^2*sqrt m)*(2*fE^2*sqrt fE) ≤ 2*rE^2*sqrt rE := by
    have hh : 2*(m*fE)^2*(sqrt m*sqrt fE) ≤ 2*rE^2*sqrt rE := by gcongr
    convert hh using 1; ring
  have hconst : (M^2*sqrt M)/(m^2*sqrt m) ≤ (M/m)^3 := by
    rw [div_le_iff₀ (show 0 < m^2*sqrt m by positivity)]
    have he : (M/m)^3*(m^2*sqrt m)=M^3*sqrt m/m := by field_simp
    rw [he,le_div_iff₀ hm]
    nlinarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ M^2 by positivity)]
  calc
    _ ≤ ((M^2*sqrt M)*(fI*sqrt fI))/((m^2*sqrt m)*(2*fE^2*sqrt fE)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((M^2*sqrt M)/(m^2*sqrt m))*(fI*sqrt fI/(2*fE^2*sqrt fE)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Graph node BNC09-04: the reverse one-step
T3<-T2 kernel is bounded by rho times the flat kernel. -/
theorem bnc0904_kernel32_flat {m M A rE rI fE fI : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (hAM : A ≤ M)
    (hfE : 0 < fE) (hfI : 0 < fI)
    (hrE : m*fE ≤ rE) (hrI : m*fI ≤ rI) :
    A/(2*sqrt rE*sqrt rI) ≤ (M/m)*(1/(2*sqrt fE*sqrt fI)) := by
  have hsE : sqrt m*sqrt fE ≤ sqrt rE := by
    rw [← sqrt_mul hm.le]
    exact sqrt_le_sqrt hrE
  have hsI : sqrt m*sqrt fI ≤ sqrt rI := by
    rw [← sqrt_mul hm.le]
    exact sqrt_le_sqrt hrI
  have hden : m*(2*sqrt fE*sqrt fI) ≤ 2*sqrt rE*sqrt rI := by
    have hh : 2*(sqrt m*sqrt fE)*(sqrt m*sqrt fI) ≤ 2*sqrt rE*sqrt rI := by gcongr
    calc
      _ = (sqrt m)^2*(2*sqrt fE*sqrt fI) := by rw [sq_sqrt hm.le]
      _ = 2*(sqrt m*sqrt fE)*(sqrt m*sqrt fI) := by ring
      _ ≤ _ := hh
  calc
    _ ≤ M/(m*(2*sqrt fE*sqrt fI)) := div_le_div₀ (hA.trans hAM) hAM (by positivity) hden
    _ = _ := by field_simp

end CriticalCollapse.Bnc04d
