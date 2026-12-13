module

public import CriticalCollapse.Proofs.Loc4A.Kernel

/-!
# FL-AB: arbitrary-order regularity up to the vertex

Source:. The finite-order extension is proved
from the source datum by the landed FL-A extension lemma.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral CriticalCollapse.Abel

/-- Graph node FL-AB: a global extension of the
source datum has exactly the source's within-interval derivatives. -/
theorem flAb_extension_derivative {ℓ : ℝ} (hℓ : 0 < ℓ) {k j : ℕ}
    {f G : ℝ → ℝ} (hG : ContDiff ℝ k G) (heq : EqOn G f (Icc 0 ℓ))
    (hj : j ≤ k) :
    EqOn (iteratedDerivWithin j f (Icc 0 ℓ)) (iteratedDeriv j G) (Icc 0 ℓ) := by
  intro x hx
  rw [iteratedDerivWithin_congr heq.symm hx]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hℓ)
    (hG.of_le (by exact_mod_cast hj)).contDiffAt hx

/-- Graph node FL-AB: formula (star) agrees
on the closed source interval with the fixed-kernel formula of an extension. -/
theorem flAb_inverse_eq_extension {ℓ : ℝ} (hℓ : 0 < ℓ) {k : ℕ}
    {f G : ℝ → ℝ} (hG : ContDiff ℝ k G) (heq : EqOn G f (Icc 0 ℓ)) (hk : 1 ≤ k) :
    EqOn (abelInverse ℓ f) (fun τ => f 0 + τ * flatKernelIntegral 0 (deriv G) τ)
      (Icc 0 ℓ) := by
  intro τ hτ
  unfold abelInverse flatKernelIntegral
  simp only [pow_zero, one_mul]
  congr 2
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  have hmem : τ * x ∈ Icc 0 ℓ :=
    ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have hd := flAb_extension_derivative hℓ hG heq hk hmem
  simpa only [iteratedDerivWithin_one, iteratedDeriv_one] using
    congrArg (fun z : ℝ => z * (1 - x) ^ (-(1 / 2 : ℝ))) hd

/-- Graph node FL-AB: for every n>=0,
C^(n+1) data invert to C^n on the entire closed interval, including its vertex.
No restriction on the interval length is needed for this regularity clause. -/
theorem flAb_regular {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 ℓ)) :
    ContDiffOn ℝ n (abelInverse ℓ f) (Icc 0 ℓ) := by
  obtain ⟨G, hG, heq⟩ := flACm3_extension hℓ (n + 1) hf
  have hG1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) G := by
    convert hG using 1; norm_cast
  have hG' := (contDiff_succ_iff_deriv.mp hG1).2.2
  have hFe : ContDiff ℝ n (fun τ => f 0 + τ * flatKernelIntegral 0 (deriv G) τ) :=
    contDiff_const.add (contDiff_id.mul (flAb_kernel_contDiff n 0 hG'))
  exact hFe.contDiffOn.congr (flAb_inverse_eq_extension hℓ hG heq (by omega))

/-- Graph node FL-AB: the explicit positive-order
derivative formula for the inverse, valid at every point of the closed interval. -/
theorem flAb_derivative_formula {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (j + 2 : ℕ) f (Icc 0 ℓ)) :
    ∀ τ ∈ Icc 0 ℓ,
      iteratedDerivWithin (j + 1) (abelInverse ℓ f) (Icc 0 ℓ) τ =
        ((j + 1 : ℕ) : ℝ) *
          flatKernelIntegral j (iteratedDerivWithin (j + 1) f (Icc 0 ℓ)) τ +
        τ * flatKernelIntegral (j + 1) (iteratedDerivWithin (j + 2) f (Icc 0 ℓ)) τ := by
  obtain ⟨G, hG, heq⟩ := flACm3_extension hℓ (j + 2) hf
  have hG1 : ContDiff ℝ (((j + 1 : ℕ) : WithTop ℕ∞) + 1) G := by
    convert hG using 1; norm_cast
  have hG' := (contDiff_succ_iff_deriv.mp hG1).2.2
  let H := flatKernelIntegral 0 (deriv G)
  have hH : ContDiff ℝ (j + 1 : ℕ) H := flAb_kernel_contDiff (j + 1) 0 hG'
  have heF := flAb_inverse_eq_extension hℓ hG heq (by omega)
  have hFd : ContDiff ℝ (j + 1 : ℕ) (fun τ => f 0 + τ * H τ) :=
    contDiff_const.add (contDiff_id.mul hH)
  have hkj := flAb_kernel_iterated j 0 (hG'.of_le (by exact_mod_cast (by omega : j ≤ j + 1)))
  have hkj1 := flAb_kernel_iterated (j + 1) 0 hG'
  intro τ hτ
  rw [iteratedDerivWithin_congr heF hτ,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hℓ) hFd.contDiffAt hτ,
    iteratedDeriv_const_add (by omega : 0 < j + 1), flAb_mul_iterated j hH τ]
  dsimp only [H]
  rw [hkj, hkj1]
  simp only [zero_add, ← iteratedDeriv_succ']
  congr 1 <;> congr 1
  all_goals
    unfold flatKernelIntegral
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hmem : τ * x ∈ Icc 0 ℓ :=
      ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
    dsimp only
    congr 2
    exact (flAb_extension_derivative hℓ hG heq (by omega) hmem).symm

end CriticalCollapse.Flat
