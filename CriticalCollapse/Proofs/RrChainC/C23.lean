module

public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set DoubleNull

/-- Graph node RR-64-B2-SIDES (C23 §4.3): the mixed lapse equation
is an identity of the actual frozen within-domain derivatives. -/
theorem rr64b2Sides_mixedLapse {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (fun q => Real.log (Omega q))) p =
      Λ/2*Omega p-partialU D phi p*partialV D phi p := by
  have h := (hsol.2.2.2.2.2.2 p hp).2.2.1
  linarith

/-- Graph node RR-64-B2-SIDES (C23 §4.3, C2-Omega-u): the mixed
lapse bound follows from the actual wave equation and the first-order
majorants, with its exact cosmological coefficient. -/
theorem rr64b2Sides_mixedLapseBound {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ O P Q : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi) {p : ℝ × ℝ} (hp : p ∈ D)
    (hO : |Omega p| ≤ O) (hP : |partialU D phi p| ≤ P) (hQ : |partialV D phi p| ≤ Q) :
    |partialU D (partialV D (fun q => Real.log (Omega q))) p| ≤ |Λ|/2*O+P*Q := by
  rw [rr64b2Sides_mixedLapse hsol hp]
  calc
    _ ≤ |Λ/2*Omega p|+|partialU D phi p*partialV D phi p| := abs_sub _ _
    _ ≤ |Λ|/2*O+P*Q := by
      rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
      exact (abs_nonneg _).trans hP

/-- Graph node RR-64-B2-SIDES (C23 §4.5, C3-ruu): differentiating
the actual radius wave equation in u gives the third radius jet, with no
bootstrap assumption at order three. -/
theorem rr64b2Sides_radiusIncoming {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialV D r)) p =
      Λ/2*(partialU D Omega p*r p+Omega p*partialU D r p) := by
  have heq : EqOn (partialU D (partialV D r)) (fun q => Λ/2*(Omega q*r q)) D := by
    intro q hq
    have h := (hsol.2.2.2.2.2.2 q hq).2.1
    linarith
  have dO := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  rw [partialU_congr heq hp, GT03.partialU_const_mul (g := fun q => Omega q*r q) _ (hsol.2.1 p hp) (dO.mul dr),
    partialU_mul (hsol.2.1 p hp) dO dr]

/-- Graph node RR-64-B2-SIDES (C23 §4.5, C3-ruV): differentiating
the radius wave equation in the outgoing direction and applying within-domain
Schwarz gives the mixed third radius jet. The closure-of-interior condition
is retained exactly where within-domain Schwarz requires it. -/
theorem rr64b2Sides_radiusMixed {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Omega r phi) {p : ℝ × ℝ} (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) :
    partialU D (partialV D (partialV D r)) p =
      Λ/2*(partialV D Omega p*r p+Omega p*partialV D r p) := by
  have heq : EqOn (partialU D (partialV D r)) (fun q => Λ/2*(Omega q*r q)) D := by
    intro q hq
    have h := (hsol.2.2.2.2.2.2 q hq).2.1
    linarith
  have hrv : ContDiffOn ℝ 2 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  have dO := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  rw [partialU_partialV_comm hrv hsol.2.1 hp hpi,partialV_congr heq hp,
    GT03.partialV_const_mul (g := fun q => Omega q*r q) _ (hsol.2.1 p hp) (dO.mul dr),partialV_mul (hsol.2.1 p hp) dO dr]

end CriticalCollapse.RrChainC
