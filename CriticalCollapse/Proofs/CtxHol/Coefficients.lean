module

public import CriticalCollapse.Proofs.CtxHol.System
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set

/-- The top-order-free scalar transport source `b_phi` in.
Its inputs involve only first scalar derivatives and radius derivatives through order two. -/
noncomputable def phiSourceU (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialU Q (partialU Q r) p * partialV Q φ p +
      partialU Q r p * phiForcing Q r φ p +
      partialU Q (partialV Q r) p * partialU Q φ p) / (2 * r p) +
    (partialU Q r p * partialV Q φ p + partialV Q r p * partialU Q φ p) *
      partialU Q r p / (2 * r p ^ 2)

/-- The symmetric top-order-free scalar transport source from. -/
noncomputable def phiSourceV (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialV Q (partialV Q r) p * partialU Q φ p +
      partialV Q r p * phiForcing Q r φ p +
      partialV Q (partialU Q r) p * partialV Q φ p) / (2 * r p) +
    (partialV Q r p * partialU Q φ p + partialU Q r p * partialV Q φ p) *
      partialV Q r p / (2 * r p ^ 2)

/-- Graph node CTX-HOL: differentiation of the scalar
forcing is linear in the pure second scalar derivative. All derivatives are frozen
within-domain derivatives; no third scalar derivative is used. -/
theorem ctxHol_phiForcing_partialU {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) (hr : ∀ p ∈ Q, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialU Q (phiForcing Q r φ) p =
      -(partialV Q r p / (2 * r p)) * partialU Q (partialU Q φ) p + phiSourceU Q r φ p := by
  have hQ := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hφ2 := hsol.2.2.2.2.1
  have dr := hr2.differentiableOn (by norm_num) p hp
  have dru := DoubleNull.differentiableWithinAt_partialU hr2 hQ hp
  have drv := DoubleNull.differentiableWithinAt_partialV hr2 hQ hp
  have dφu := DoubleNull.differentiableWithinAt_partialU hφ2 hQ hp
  have dφv := DoubleNull.differentiableWithinAt_partialV hφ2 hQ hp
  have hden := dr.hasFDerivWithinAt.const_mul 2
  have hinv := (hasDerivAt_inv (mul_ne_zero (by norm_num) (hr p hp).ne')).comp_hasFDerivWithinAt p hden
  have hd := (((dru.hasFDerivWithinAt.mul dφv.hasFDerivWithinAt).add
    (drv.hasFDerivWithinAt.mul dφu.hasFDerivWithinAt)).neg).mul hinv
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
    (hd.fderivWithin (hQ p hp))
  have heq : partialU Q (phiForcing Q r φ) p =
    -(partialU Q r p * partialV Q φ p + partialV Q r p * partialU Q φ p) *
      (-((2 * r p) ^ 2)⁻¹ * (2 * partialU Q r p)) +
    (2 * r p)⁻¹ *
      -((partialU Q r p * partialU Q (partialV Q φ) p +
          partialV Q φ p * partialU Q (partialU Q r) p) +
        (partialV Q r p * partialU Q (partialU Q φ) p +
          partialU Q φ p * partialU Q (partialV Q r) p)) := by
    unfold phiForcing
    simpa only [partialU, div_eq_mul_inv, Pi.mul_def, Pi.neg_def, Pi.add_def,
      Function.comp_def, smul_apply, neg_apply, add_apply, smul_eq_mul] using he
  rw [heq]
  rw [(ctxHol_mixed_equations hsol hr).1 hp]
  unfold phiSourceU
  field_simp [(hr p hp).ne']
  ring

/-- Graph node CTX-HOL: the symmetric scalar
linearization in the `v` direction. The closure-interior condition is the elementary
geometry of the source's nondegenerate closed rectangle. -/
theorem ctxHol_phiForcing_partialV {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) (hr : ∀ p ∈ Q, 0 < r p)
    (hint : Q ⊆ closure (interior Q)) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialV Q (phiForcing Q r φ) p =
      -(partialU Q r p / (2 * r p)) * partialV Q (partialV Q φ) p + phiSourceV Q r φ p := by
  have hQ := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hφ2 := hsol.2.2.2.2.1
  have dr := hr2.differentiableOn (by norm_num) p hp
  have dru := DoubleNull.differentiableWithinAt_partialU hr2 hQ hp
  have drv := DoubleNull.differentiableWithinAt_partialV hr2 hQ hp
  have dφu := DoubleNull.differentiableWithinAt_partialU hφ2 hQ hp
  have dφv := DoubleNull.differentiableWithinAt_partialV hφ2 hQ hp
  have hden := dr.hasFDerivWithinAt.const_mul 2
  have hinv := (hasDerivAt_inv (mul_ne_zero (by norm_num) (hr p hp).ne')).comp_hasFDerivWithinAt p hden
  have hd := (((dru.hasFDerivWithinAt.mul dφv.hasFDerivWithinAt).add
    (drv.hasFDerivWithinAt.mul dφu.hasFDerivWithinAt)).neg).mul hinv
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
    (hd.fderivWithin (hQ p hp))
  have heq : partialV Q (phiForcing Q r φ) p =
    -(partialU Q r p * partialV Q φ p + partialV Q r p * partialU Q φ p) *
      (-((2 * r p) ^ 2)⁻¹ * (2 * partialV Q r p)) +
    (2 * r p)⁻¹ *
      -((partialU Q r p * partialV Q (partialV Q φ) p +
          partialV Q φ p * partialV Q (partialU Q r) p) +
        (partialV Q r p * partialV Q (partialU Q φ) p +
          partialU Q φ p * partialV Q (partialV Q r) p)) := by
    unfold phiForcing
    simpa only [partialV, div_eq_mul_inv, Pi.mul_def, Pi.neg_def, Pi.add_def,
      Function.comp_def, smul_apply, neg_apply, add_apply, smul_eq_mul] using he
  rw [heq, Calc.partialV_partialU_comm hQ hint hφ2 hp,
    (ctxHol_mixed_equations hsol hr).1 hp]
  unfold phiSourceV
  field_simp [(hr p hp).ne']
  ring

/-- Graph node CTX-HOL: both scalar transport
coefficients and top-order-free sources are `C¹` under exactly the source regularity. -/
theorem ctxHol_scalarCoefficients_regular {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) (hr : ∀ p ∈ Q, 0 < r p) :
    ContDiffOn ℝ 1 (fun p => -(partialV Q r p / (2 * r p))) Q ∧
    ContDiffOn ℝ 1 (phiSourceU Q r φ) Q ∧
    ContDiffOn ℝ 1 (fun p => -(partialU Q r p / (2 * r p))) Q ∧
    ContDiffOn ℝ 1 (phiSourceV Q r φ) Q := by
  have hQ := hsol.2.1
  have hr1 : ContDiffOn ℝ 1 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hru2 := Calc.contDiffOn_partialU hQ (n := 2) hsol.2.2.2.1
  have hrv2 := Calc.contDiffOn_partialV hQ (n := 2) hsol.2.2.2.1
  have hru : ContDiffOn ℝ 1 (partialU Q r) Q := hru2.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 1 (partialV Q r) Q := hrv2.of_le (by norm_num)
  have hruu := Calc.contDiffOn_partialU hQ (n := 1) hru2
  have hruv := Calc.contDiffOn_partialU hQ (n := 1) hrv2
  have hrvv := Calc.contDiffOn_partialV hQ (n := 1) hrv2
  have hrvu := Calc.contDiffOn_partialV hQ (n := 1) hru2
  have hφu := Calc.contDiffOn_partialU hQ (n := 1) hsol.2.2.2.2.1
  have hφv := Calc.contDiffOn_partialV hQ (n := 1) hsol.2.2.2.2.1
  have hF := (ctxHol_forcing_regular hsol hr).2.1
  have hden : ∀ p ∈ Q, 2 * r p ≠ 0 := fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne'
  have hden2 : ∀ p ∈ Q, 2 * r p ^ 2 ≠ 0 :=
    fun p hp => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr p hp).ne')
  refine ⟨(hrv.div (contDiffOn_const.mul hr1) hden).neg, ?_,
    (hru.div (contDiffOn_const.mul hr1) hden).neg, ?_⟩
  · have hleft := (((hruu.mul hφv).add (hru.mul hF)).add (hruv.mul hφu)).neg.div
      (contDiffOn_const.mul hr1) hden
    have hright := (((hru.mul hφv).add (hrv.mul hφu)).mul hru).div
      (contDiffOn_const.mul (hr1.pow 2)) hden2
    exact hleft.add hright
  · have hleft := (((hrvv.mul hφu).add (hrv.mul hF)).add (hrvu.mul hφv)).neg.div
      (contDiffOn_const.mul hr1) hden
    have hright := (((hrv.mul hφu).add (hru.mul hφv)).mul hrv).div
      (contDiffOn_const.mul (hr1.pow 2)) hden2
    exact hleft.add hright

end CriticalCollapse.CtxHol
