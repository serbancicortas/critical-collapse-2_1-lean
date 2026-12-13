module

public import CriticalCollapse.Proofs.Geom2.AxcConstant

@[expose] public section

namespace CriticalCollapse
namespace AxcK

open Real

/-- The coefficient ratio `rho = (1 + kappa) / (1 - kappa)` from
 §B.3, Lemma G L.250-L256 and Lemma K L.265. -/
noncomputable def axcRho (kappa : ℝ) : ℝ := (1 + kappa) / (1 - kappa)

/-- The two-step factor in §B.3, Lemma K (K3), L.265. -/
noncomputable def axcLambda (kappa : ℝ) : ℝ :=
  axcRho kappa ^ 2 * (Real.sqrt (axcRho kappa) * (Real.pi / 2) - 1)

/-- Graph node GT-AXC#two-step, §B.3, Lemma K (K4), L.266:
for the range needed by AXC-E, the two-step factor obeys the stated exponential bound. -/
theorem axcLambda_exp_bound {kappa : ℝ} (hk0 : 0 ≤ kappa)
    (hk : kappa ≤ 1 / 50) :
    axcLambda kappa ≤ Real.exp (20 * kappa / 3) *
      (Real.pi / 2 - 1 + 4 * kappa / 3) := by
  have hkhalf : kappa ≤ 1 / 2 := by linarith
  have hden : 0 < 1 - kappa := by linarith
  have hplus : 0 < 1 + kappa := by linarith
  have hrho : 0 < axcRho kappa := by
    unfold axcRho
    exact div_pos hplus hden
  have hlogplus : Real.log (1 + kappa) ≤ kappa := by
    have h := Real.log_le_sub_one_of_pos hplus
    linarith
  have hinvpos : 0 < (1 - kappa)⁻¹ := inv_pos.mpr hden
  have hloginv : Real.log ((1 - kappa)⁻¹) ≤ (1 - kappa)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos hinvpos
  have hfrac : kappa / (1 - kappa) ≤ 5 * kappa / 4 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hlogrho : Real.log (axcRho kappa) ≤ 9 * kappa / 4 := by
    rw [show axcRho kappa = (1 + kappa) / (1 - kappa) by rfl,
      Real.log_div hplus.ne' hden.ne']
    have hlogden : -Real.log (1 - kappa) = Real.log ((1 - kappa)⁻¹) := by
      rw [Real.log_inv]
    have hcalc : (1 - kappa)⁻¹ - 1 = kappa / (1 - kappa) := by field_simp; ring
    linarith [hlogplus, hloginv, hlogden, hcalc]
  have hlogrho' : Real.log (axcRho kappa) ≤ 8 * kappa / 3 := by
    linarith
  have hrhoExp : axcRho kappa ≤ Real.exp (8 * kappa / 3) :=
    (Real.log_le_iff_le_exp hrho).1 hlogrho'
  have hsqrt : Real.sqrt (axcRho kappa) ≤ 1 + 4 * kappa / 3 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hden' : 0 < 1 - kappa := hden
      unfold axcRho
      apply (div_le_iff₀ hden').2
      nlinarith [sq_nonneg kappa]
  have hsqrt1 : Real.sqrt (axcRho kappa) - 1 ≤ 4 * kappa / 3 := by linarith
  have hrho2 : axcRho kappa ^ 2 ≤ Real.exp (16 * kappa / 3) := by
    calc
      axcRho kappa ^ 2 ≤ Real.exp (8 * kappa / 3) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hrhoExp 2
      _ = Real.exp (16 * kappa / 3) := by rw [← Real.exp_nat_mul]; ring_nf
  have hcoeff : 0 ≤ Real.pi / 2 - 1 := by
    linarith [Real.one_le_pi_div_two]
  have hsplit : axcLambda kappa = axcRho kappa ^ 2 *
        (Real.sqrt (axcRho kappa) * (Real.pi / 2 - 1) +
          (Real.sqrt (axcRho kappa) - 1)) := by
    unfold axcLambda
    congr 1
    ring
  rw [hsplit]
  have hmain : axcRho kappa ^ 2 *
      (Real.sqrt (axcRho kappa) * (Real.pi / 2 - 1)) ≤
      Real.exp (20 * kappa / 3) * (Real.pi / 2 - 1) := by
    have hm := mul_le_mul hrho2 hsqrt (Real.sqrt_nonneg _) (Real.exp_nonneg _)
    have hsmall : 1 + 4 * kappa / 3 ≤ Real.exp (4 * kappa / 3) := by
      simpa [add_comm] using (Real.add_one_le_exp (4 * kappa / 3))
    have heq : Real.exp (16 * kappa / 3) * Real.exp (4 * kappa / 3) =
        Real.exp (20 * kappa / 3) := by rw [← Real.exp_add]; congr 1; ring
    calc
      axcRho kappa ^ 2 * (Real.sqrt (axcRho kappa) * (Real.pi / 2 - 1)) ≤
          (Real.exp (16 * kappa / 3) * Real.exp (4 * kappa / 3)) *
            (Real.pi / 2 - 1) := by
        have hm' := mul_le_mul_of_nonneg_right hm hcoeff
        have hb := mul_le_mul_of_nonneg_left hsmall
          (Real.exp_nonneg (16 * kappa / 3))
        have hb' := mul_le_mul_of_nonneg_right hb hcoeff
        calc
          axcRho kappa ^ 2 * (Real.sqrt (axcRho kappa) * (Real.pi / 2 - 1)) ≤
              Real.exp (16 * kappa / 3) * (1 + 4 * kappa / 3) *
                (Real.pi / 2 - 1) := by simpa [mul_assoc] using hm'
          _ ≤ (Real.exp (16 * kappa / 3) * Real.exp (4 * kappa / 3)) *
                (Real.pi / 2 - 1) := hb'
      _ = Real.exp (20 * kappa / 3) * (Real.pi / 2 - 1) := by rw [heq]
  have htail : axcRho kappa ^ 2 * (Real.sqrt (axcRho kappa) - 1) ≤
      Real.exp (20 * kappa / 3) * (4 * kappa / 3) := by
    have hrho1 : 1 ≤ axcRho kappa := by
      unfold axcRho
      apply (le_div_iff₀ hden).2
      nlinarith
    have hsqrt1nonneg : 0 ≤ Real.sqrt (axcRho kappa) - 1 := by
      have h := Real.sqrt_le_sqrt hrho1
      norm_num at h ⊢
      linarith
    have hmul := mul_le_mul hrho2 hsqrt1 hsqrt1nonneg (Real.exp_nonneg _)
    have he : Real.exp (16 * kappa / 3) ≤ Real.exp (20 * kappa / 3) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      axcRho kappa ^ 2 * (Real.sqrt (axcRho kappa) - 1) ≤
          Real.exp (16 * kappa / 3) * (4 * kappa / 3) := hmul
      _ ≤ Real.exp (20 * kappa / 3) * (4 * kappa / 3) :=
        mul_le_mul_of_nonneg_right he (by positivity)
  have hexpnonneg : 0 ≤ Real.exp (20 * kappa / 3) := (Real.exp_pos _).le
  calc
    axcRho kappa ^ 2 *
        (Real.sqrt (axcRho kappa) * (Real.pi / 2 - 1) +
          (Real.sqrt (axcRho kappa) - 1)) =
        axcRho kappa ^ 2 * (Real.sqrt (axcRho kappa) * (Real.pi / 2 - 1)) +
          axcRho kappa ^ 2 * (Real.sqrt (axcRho kappa) - 1) := by ring
    _ ≤ Real.exp (20 * kappa / 3) * (Real.pi / 2 - 1) +
          Real.exp (20 * kappa / 3) * (4 * kappa / 3) := add_le_add hmain htail
    _ = Real.exp (20 * kappa / 3) * (Real.pi / 2 - 1 + 4 * kappa / 3) := by ring

/-- Graph node GT-AXC#two-step, §B.3, Lemma K (K4), L.266:
the endpoint factor satisfies the strict numerical bound used in AXC-E. -/
theorem axcLambda_one_fiftieth : axcLambda (1 / 50) < 653 / 1000 := by
  have hs : Real.sqrt (axcRho (1 / 50)) ≤ (10203 : ℝ) / 10000 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · norm_num [axcRho]
  have hr : axcRho (1 / 50) ^ 2 ≤ (10833 : ℝ) / 10000 := by
    norm_num [axcRho]
  have hpi : Real.pi / 2 < (15708 : ℝ) / 10000 := by
    have := Real.pi_lt_d4
    norm_num at this ⊢
    linarith
  have hfac : Real.sqrt (axcRho (1 / 50)) * (Real.pi / 2) - 1 ≤
      (6027 : ℝ) / 10000 := by
    have h := mul_le_mul hs hpi.le (by positivity : 0 ≤ Real.pi / 2)
      (by positivity : 0 ≤ (10203 : ℝ) / 10000)
    nlinarith
  unfold axcLambda
  have hfac0 : 0 ≤ Real.sqrt (axcRho (1 / 50)) * (Real.pi / 2) - 1 := by
    have hp : (1 : ℝ) ≤ Real.pi / 2 := Real.one_le_pi_div_two
    have hrho1 : (1 : ℝ) ≤ axcRho (1 / 50) := by norm_num [axcRho]
    have hs1 : (1 : ℝ) ≤ Real.sqrt (axcRho (1 / 50)) := by
      have h := Real.sqrt_le_sqrt hrho1
      simpa using h
    nlinarith
  have hmul := mul_le_mul hr hfac hfac0
    (by positivity : 0 ≤ (10833 : ℝ) / 10000)
  norm_num at hmul ⊢
  nlinarith [hmul]

/-- Graph node GT-AXC#two-step, §B.3, Lemma K (K4), L.266:
the flat two-step factor is the landed corner constant. -/
theorem axcLambda_zero : axcLambda 0 = Real.pi / 2 - 1 := by
  simp [axcLambda, axcRho]

/-- Graph node GT-AXC#two-step, §B.3, Lemma K (K4):
the coefficient factor is monotone on the range used in the corner argument. -/
theorem axcLambda_mono_on {kappa₁ kappa₂ : ℝ}
    (h₁ : 0 ≤ kappa₁) (h₂ : kappa₁ ≤ kappa₂) (h₃ : kappa₂ ≤ 1 / 50) :
    axcLambda kappa₁ ≤ axcLambda kappa₂ := by
  have hd₁ : 0 < 1 - kappa₁ := by linarith
  have hd₂ : 0 < 1 - kappa₂ := by linarith
  have hr₁ : 1 ≤ axcRho kappa₁ := by
    unfold axcRho
    apply (le_div_iff₀ hd₁).2
    nlinarith
  have hr₂ : 1 ≤ axcRho kappa₂ := by
    unfold axcRho
    apply (le_div_iff₀ hd₂).2
    nlinarith
  have hrmono : axcRho kappa₁ ≤ axcRho kappa₂ := by
    unfold axcRho
    apply (div_le_div_iff₀ hd₁ hd₂).2
    nlinarith
  have hroot₁ : 1 ≤ Real.sqrt (axcRho kappa₁) := by
    have h := Real.sqrt_le_sqrt hr₁
    simpa using h
  have hroot : Real.sqrt (axcRho kappa₁) ≤ Real.sqrt (axcRho kappa₂) :=
    Real.sqrt_le_sqrt hrmono
  have hpow : axcRho kappa₁ ^ 2 ≤ axcRho kappa₂ ^ 2 := by
    nlinarith [sq_nonneg (axcRho kappa₂ - axcRho kappa₁)]
  have hpi : 0 < Real.pi / 2 := by positivity
  have hpi1 : 1 ≤ Real.pi / 2 := Real.one_le_pi_div_two
  have hb₁ : 0 ≤ Real.sqrt (axcRho kappa₁) * (Real.pi / 2) - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hroot₁ hpi.le]
  have hb : Real.sqrt (axcRho kappa₁) * (Real.pi / 2) - 1 ≤
      Real.sqrt (axcRho kappa₂) * (Real.pi / 2) - 1 := by
    have h := mul_le_mul_of_nonneg_right hroot hpi.le
    linarith
  unfold axcLambda
  exact mul_le_mul hpow hb hb₁ (by positivity)

/-- Graph node GT-AXC#two-step, §B.3, Lemma K (K3), L.256 and L.265:
the geometry bounds' opposite `a/b` factors cancel in the two-step product. -/
theorem ratioProduct_bound {a b rho s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hrho : 0 ≤ rho) (ht : 0 ≤ t)
    (hsb : s ≤ rho * a / b) (htb : t ≤ rho * b / a) : s * t ≤ rho ^ 2 := by
  calc
    s * t ≤ (rho * a / b) * (rho * b / a) :=
      mul_le_mul hsb htb ht (div_nonneg (mul_nonneg hrho ha.le) hb.le)
    _ = rho ^ 2 := by field_simp

end AxcK
end CriticalCollapse
