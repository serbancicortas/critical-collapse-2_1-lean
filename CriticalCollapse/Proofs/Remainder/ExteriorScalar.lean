module

public import CriticalCollapse.Proofs.Remainder.ExteriorIdentities
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- EXT-BOOT / EXT-D2 (EXTE-CLOSE L90–96): exact scalar-wave
difference at the same label in the two charts. Each frozen derivative
retains its own original domain. No small relative difference is assumed. -/
theorem exterior_scalar_difference {D E : Set (ℝ × ℝ)} {Λ ε : ℝ}
    {Ω r φ Ωε rε φε : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ D Ω r φ)
    (he : IsDoubleNullSolution 2 Λ E Ωε rε φε)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpe : p ∈ E) (hr : r p ≠ 0) (hre : rε p ≠ 0) :
    2*(partialU E (partialV E φε) p-(1-ε)*partialU D (partialV D φ) p)+
      (partialU E rε p/rε p)*(partialV E φε p-(1-ε)*partialV D φ p)+
      (partialV E rε p/rε p)*(partialU E φε p-(1-ε)*partialU D φ p) =
      -(1-ε)*((partialU E rε p/rε p-partialU D r p/r p)*partialV D φ p+
        (partialV E rε p/rε p-partialV D r p/r p)*partialU D φ p) := by
  have H := (h.2.2.2.2.2.2 p hp).1
  have He := (he.2.2.2.2.2.2 p hpe).1
  field_simp [hr,hre]
  linear_combination r p*He-(1-ε)*rε p*H

/-- EXT-BOOT / EXT-D2 (EXTE-CLOSE L96): both quotient
differences are telescoped at the same coordinate label. -/
theorem exterior_coefficient_difference {r rε a aε b bε : ℝ} (hr : r ≠ 0) (hre : rε ≠ 0) :
    aε/rε-a/r = (aε-a)/rε-a*(rε-r)/(r*rε) ∧
    bε/rε-b/r = (bε-b)/rε-b*(rε-r)/(r*rε) := by
  constructor <;> field_simp <;> ring

/-- EXT-BOOT / EXT-D2 (EXTE-CLOSE L95,L248): the incoming
square-root integrating factor for the inhomogeneous scalar transport.
The forcing equation is an analytic input to this calculus helper. -/
theorem scalar_incoming_factor {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {r Φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r D) (hf : ContDiffOn ℝ 2 Φ D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) {F : ℝ}
    (hw : 2*partialU D (partialV D Φ) p+
      (partialU D r p/r p)*partialV D Φ p+
      (partialV D r p/r p)*partialU D Φ p = F) :
    partialU D (fun q => Real.sqrt (r q)*partialV D Φ q) p =
      Real.sqrt (r p)/2*(F-(partialV D r p/r p)*partialU D Φ p) := by
  have hrd := hr.differentiableOn one_ne_zero p hp
  have hfd := (Calc.contDiffOn_partialV hD hf).differentiableOn one_ne_zero p hp
  have hs : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have hs2 := Real.sq_sqrt hrp.le
  have hroot : partialU D (fun q => Real.sqrt (r q)) p =
      partialU D r p/(2*Real.sqrt (r p)) := by
    rw [partialU_eq_of_hasFDerivWithinAt (hrd.hasFDerivWithinAt.sqrt hrp.ne') (hD p hp)]
    simp [partialU,smul_eq_mul,mul_comm]
    field_simp
  rw [partialU_mul (hD p hp) (hrd.sqrt hrp.ne') hfd,hroot]
  have hw' : 2*r p*partialU D (partialV D Φ) p+
      partialU D r p*partialV D Φ p+partialV D r p*partialU D Φ p = r p*F := by
    have H := congrArg (fun z => r p*z) hw
    field_simp [hrp.ne'] at H
    nlinarith only [H]
  field_simp [hs,hrp.ne']
  rw [hs2]
  linear_combination r p*hw'

end CriticalCollapse.Remainder
