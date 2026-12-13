module

public import CriticalCollapse.Proofs.CtxHol.Coefficients
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set

/-- Graph node CTX-HOL: differentiation
of the positive lapse agrees with `Omega² * d omega` for the frozen log lapse. -/
theorem ctxHol_lapse_derivatives {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialU Q Ω2 p = Ω2 p * partialU Q (fun p => Real.log (Ω2 p)) p ∧
    partialV Q Ω2 p = Ω2 p * partialV Q (fun p => Real.log (Ω2 p)) p := by
  have hd := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hne := (hsol.2.2.2.2.2.1 p hp).ne'
  constructor
  · rw [GT03.partialU_log (hsol.2.1 p hp) hd hne,← mul_assoc,mul_inv_cancel₀ hne,one_mul]
  · rw [GT03.partialV_log (hsol.2.1 p hp) hd hne,← mul_assoc,mul_inv_cancel₀ hne,one_mul]

/-- Graph node CTX-HOL: the `u` derivative
of the logarithmic lapse forcing is linear in the pure second scalar derivative. -/
theorem ctxHol_omegaForcing_partialU {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) (hr : ∀ p ∈ Q, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialU Q (omegaForcing Λ Q Ω2 φ) p =
      -partialU Q (partialU Q φ) p * partialV Q φ p -
        partialU Q φ p * phiForcing Q r φ p +
        Λ / 2 * Ω2 p * partialU Q (fun p => Real.log (Ω2 p)) p := by
  have hQ := hsol.2.1
  have hφ2 := hsol.2.2.2.2.1
  have du := DoubleNull.differentiableWithinAt_partialU hφ2 hQ hp
  have dv := DoubleNull.differentiableWithinAt_partialV hφ2 hQ hp
  have dΩ := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hd := (du.hasFDerivWithinAt.mul dv.hasFDerivWithinAt).neg.add
    (dΩ.hasFDerivWithinAt.const_mul (Λ / 2))
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (hd.fderivWithin (hQ p hp))
  have heq : partialU Q (omegaForcing Λ Q Ω2 φ) p =
      -(partialU Q φ p * partialU Q (partialV Q φ) p +
        partialV Q φ p * partialU Q (partialU Q φ) p) + Λ / 2 * partialU Q Ω2 p := by
    unfold omegaForcing
    simpa only [partialU,Pi.mul_def,Pi.neg_def,Pi.add_def,add_apply,neg_apply,smul_apply,smul_eq_mul] using he
  rw [(ctxHol_mixed_equations hsol hr).1 hp,
    (ctxHol_lapse_derivatives hsol hp).1] at heq
  rw [heq]
  ring

/-- Graph node CTX-HOL: the `v` derivative
of the logarithmic lapse forcing is linear in the pure second scalar derivative. -/
theorem ctxHol_omegaForcing_partialV {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) (hr : ∀ p ∈ Q, 0 < r p)
    (hint : Q ⊆ closure (interior Q))
    {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialV Q (omegaForcing Λ Q Ω2 φ) p =
      -partialV Q (partialV Q φ) p * partialU Q φ p -
        partialV Q φ p * phiForcing Q r φ p +
        Λ / 2 * Ω2 p * partialV Q (fun p => Real.log (Ω2 p)) p := by
  have hQ := hsol.2.1
  have hφ2 := hsol.2.2.2.2.1
  have du := DoubleNull.differentiableWithinAt_partialU hφ2 hQ hp
  have dv := DoubleNull.differentiableWithinAt_partialV hφ2 hQ hp
  have dΩ := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hd := (du.hasFDerivWithinAt.mul dv.hasFDerivWithinAt).neg.add
    (dΩ.hasFDerivWithinAt.const_mul (Λ / 2))
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (hd.fderivWithin (hQ p hp))
  have heq : partialV Q (omegaForcing Λ Q Ω2 φ) p =
      -(partialU Q φ p * partialV Q (partialV Q φ) p +
        partialV Q φ p * partialV Q (partialU Q φ) p) + Λ / 2 * partialV Q Ω2 p := by
    unfold omegaForcing
    simpa only [partialV,Pi.mul_def,Pi.neg_def,Pi.add_def,add_apply,neg_apply,smul_apply,smul_eq_mul] using he
  rw [Calc.partialV_partialU_comm hQ hint hφ2 hp] at heq
  rw [(ctxHol_mixed_equations hsol hr).1 hp,
    (ctxHol_lapse_derivatives hsol hp).2] at heq
  rw [heq]
  ring

/-- Graph node CTX-HOL: first `u` derivative
of the radius forcing, expressed with the log lapse. -/
theorem ctxHol_radiusForcing_partialU {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialU Q (radiusForcing Λ Ω2 r) p =
      Λ / 2 * Ω2 p * (partialU Q (fun p => Real.log (Ω2 p)) p * r p + partialU Q r p) := by
  have hQ := hsol.2.1 p hp
  have dΩ := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have hdA : DifferentiableWithinAt ℝ (fun p => Λ / 2 * Ω2 p) Q p := dΩ.const_mul (Λ / 2)
  unfold radiusForcing
  rw [DoubleNull.partialU_mul hQ hdA dr, GT03.partialU_const_mul (Λ / 2) hQ dΩ,
    (ctxHol_lapse_derivatives hsol hp).1]
  ring

/-- Graph node CTX-HOL: the twice-`u`-commuted
radius forcing is linear in the pure second log lapse derivative, with exactly
the low-order remainder displayed in the source. -/
theorem ctxHol_radiusForcing_partialU_partialU {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialU Q (partialU Q (radiusForcing Λ Ω2 r)) p =
      Λ / 2 * Ω2 p * (partialU Q (partialU Q (fun p => Real.log (Ω2 p))) p * r p +
        (partialU Q (fun p => Real.log (Ω2 p)) p) ^ 2 * r p +
        2 * partialU Q (fun p => Real.log (Ω2 p)) p * partialU Q r p +
        partialU Q (partialU Q r) p) := by
  let ω := fun p => Real.log (Ω2 p)
  have hQ := hsol.2.1
  have hω : ContDiffOn ℝ 2 ω Q := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have dω := DoubleNull.differentiableWithinAt_partialU hω hQ hp
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have dr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have dru := DoubleNull.differentiableWithinAt_partialU dr2 hQ hp
  have dΩ := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hdA : DifferentiableWithinAt ℝ (fun p => Λ / 2 * Ω2 p) Q p := dΩ.const_mul (Λ / 2)
  have hdB : DifferentiableWithinAt ℝ (fun p => partialU Q ω p * r p + partialU Q r p) Q p :=
    (dω.mul dr).add dru
  rw [DoubleNull.partialU_congr (fun q hq => ctxHol_radiusForcing_partialU hsol hq) hp]
  have hbder := DoubleNull.partialU_add (hQ p hp) (dω.mul dr) dru
  change partialU Q (fun p => partialU Q ω p * r p + partialU Q r p) p = _ at hbder
  have hmder := DoubleNull.partialU_mul (hQ p hp) dω dr
  change partialU Q (partialU Q ω * r) p = _ at hmder
  rw [DoubleNull.partialU_mul (hQ p hp) hdA hdB,
    GT03.partialU_const_mul (Λ / 2) (hQ p hp) dΩ, hbder,
    hmder,
    (ctxHol_lapse_derivatives hsol hp).1]
  change _ = Λ / 2 * Ω2 p * (partialU Q (partialU Q ω) p * r p +
    (partialU Q ω p) ^ 2 * r p + 2 * partialU Q ω p * partialU Q r p +
    partialU Q (partialU Q r) p)
  ring

/-- Graph node CTX-HOL: first `v` derivative
of the radius forcing, expressed with the log lapse. -/
theorem ctxHol_radiusForcing_partialV {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialV Q (radiusForcing Λ Ω2 r) p =
      Λ / 2 * Ω2 p * (partialV Q (fun p => Real.log (Ω2 p)) p * r p + partialV Q r p) := by
  have hQ := hsol.2.1 p hp
  have dΩ := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have hdA : DifferentiableWithinAt ℝ (fun p => Λ / 2 * Ω2 p) Q p := dΩ.const_mul (Λ / 2)
  unfold radiusForcing
  rw [DoubleNull.partialV_mul hQ hdA dr, GT03.partialV_const_mul (Λ / 2) hQ dΩ,
    (ctxHol_lapse_derivatives hsol hp).2]
  ring

/-- Graph node CTX-HOL: the twice-`v`-commuted
radius forcing is linear in the pure second log lapse derivative, with exactly
the low-order remainder displayed in the source. -/
theorem ctxHol_radiusForcing_partialV_partialV {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialV Q (partialV Q (radiusForcing Λ Ω2 r)) p =
      Λ / 2 * Ω2 p * (partialV Q (partialV Q (fun p => Real.log (Ω2 p))) p * r p +
        (partialV Q (fun p => Real.log (Ω2 p)) p) ^ 2 * r p +
        2 * partialV Q (fun p => Real.log (Ω2 p)) p * partialV Q r p +
        partialV Q (partialV Q r) p) := by
  let ω := fun p => Real.log (Ω2 p)
  have hQ := hsol.2.1
  have hω : ContDiffOn ℝ 2 ω Q := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have dω := DoubleNull.differentiableWithinAt_partialV hω hQ hp
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have dr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have dru := DoubleNull.differentiableWithinAt_partialV dr2 hQ hp
  have dΩ := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hdA : DifferentiableWithinAt ℝ (fun p => Λ / 2 * Ω2 p) Q p := dΩ.const_mul (Λ / 2)
  have hdB : DifferentiableWithinAt ℝ (fun p => partialV Q ω p * r p + partialV Q r p) Q p :=
    (dω.mul dr).add dru
  rw [DoubleNull.partialV_congr (fun q hq => ctxHol_radiusForcing_partialV hsol hq) hp]
  have hbder := DoubleNull.partialV_add (hQ p hp) (dω.mul dr) dru
  change partialV Q (fun p => partialV Q ω p * r p + partialV Q r p) p = _ at hbder
  have hmder := DoubleNull.partialV_mul (hQ p hp) dω dr
  change partialV Q (partialV Q ω * r) p = _ at hmder
  rw [DoubleNull.partialV_mul (hQ p hp) hdA hdB,
    GT03.partialV_const_mul (Λ / 2) (hQ p hp) dΩ, hbder,
    hmder,
    (ctxHol_lapse_derivatives hsol hp).2]
  change _ = Λ / 2 * Ω2 p * (partialV Q (partialV Q ω) p * r p +
    (partialV Q ω p) ^ 2 * r p + 2 * partialV Q ω p * partialV Q r p +
    partialV Q (partialV Q r) p)
  ring

end CriticalCollapse.CtxHol
