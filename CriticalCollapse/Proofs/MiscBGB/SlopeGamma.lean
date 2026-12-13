module

public import CriticalCollapse.Proofs.MiscBGB.SlopeCalculus

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi

/-- S2-SLOPE-E calculus (BDFAM-CLOSE section 2.2): differentiate the
second gamma polynomial using the within-domain product rule. -/
theorem outgoing_gamma_polynomial {D : Set (ℝ × ℝ)}
    {F G R P Q : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p)
    (dF : DifferentiableWithinAt ℝ F D p) (dG : DifferentiableWithinAt ℝ G D p)
    (dR : DifferentiableWithinAt ℝ R D p) (dP : DifferentiableWithinAt ℝ P D p)
    (dQ : DifferentiableWithinAt ℝ Q D p) :
    partialV D (fun q => F q * R q * P q ^ 2 + G q * P q ^ 2 +
      2 * G q * R q * P q * Q q) p =
      partialV D F p * R p * P p ^ 2 + F p * partialV D R p * P p ^ 2 +
      2 * F p * R p * P p * partialV D P p +
      partialV D G p * P p ^ 2 + 2 * G p * P p * partialV D P p +
      2 * partialV D G p * R p * P p * Q p +
      2 * G p * partialV D R p * P p * Q p +
      2 * G p * R p * partialV D P p * Q p +
      2 * G p * R p * P p * partialV D Q p := by
  simp (disch := first | assumption | fun_prop) only
    [DoubleNull.partialV_add, DoubleNull.partialV_mul,
      DoubleNull.partialV_sq]
  rw [show partialV D (fun _ => (2 : ℝ)) p = 0 by simp [partialV]]
  ring

/-- S2-SLOPE-E local regularity (BDFAM-CLOSE section 2.2): the first
two radial scalar derivatives are differentiable at a point with nonzero
Jacobian. No global nonzero-Jacobian assumption is used. -/
theorem radial_scalar_differentiable {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hphi : ContDiffOn ℝ 3 phi D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hv : partialV D r p ≠ 0) :
    DifferentiableWithinAt ℝ (radial D r phi) D p ∧
    DifferentiableWithinAt ℝ (radial D r (radial D r phi)) D p := by
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 2 phi D := hphi.of_le (by norm_num)
  have dr1 := DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have dp1 := DoubleNull.differentiableWithinAt_partialV hp2 hD hp
  have dr2 := DoubleNull.differentiableWithinAt_partialV
    (Calc.contDiffOn_partialV hD hr) hD hp
  have dp2 := DoubleNull.differentiableWithinAt_partialV
    (Calc.contDiffOn_partialV hD hphi) hD hp
  have di := dr1.inv hv
  have heq : EqOn (radial D r (radial D r phi))
      (fun q => partialV D (partialV D phi) q * (partialV D r q)⁻¹ ^ 2 -
        partialV D (partialV D r) q * partialV D phi q * (partialV D r q)⁻¹ ^ 3) D := by
    intro q hq
    by_cases hqv : partialV D r q = 0
    · simp [radial, hqv]
    · exact endpoint_radial_two hD hr2 hp2 hq hqv
  refine ⟨?_, ?_⟩
  · change DifferentiableWithinAt ℝ (fun q => partialV D phi q / partialV D r q) D p
    have di' : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := dr1.inv hv
    have dm : DifferentiableWithinAt ℝ (fun q => partialV D phi q * (partialV D r q)⁻¹) D p := by fun_prop
    simpa only [div_eq_mul_inv] using dm
  exact ((dp2.mul (di.pow 2)).sub ((dr2.mul dp1).mul (di.pow 3))).congr heq (heq hp)

/-- S2-SLOPE-E calculus (BDFAM-CLOSE section 2.2): the first-radial
gamma slope is derived from the landed gamma equation. -/
theorem outgoing_gamma_one {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {Lambda : ℝ} (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    partialV D (radial D r (bondiGamma D O r)) p =
      partialV D (bondiGamma D O r) p * r p * (radial D r phi p) ^ 2 +
      bondiGamma D O r p * partialV D r p * (radial D r phi p) ^ 2 +
      2 * bondiGamma D O r p * r p * radial D r phi p *
        partialV D (radial D r phi) p := by
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have dr := hr3.differentiableOn (by norm_num) p hp
  have drv := DoubleNull.differentiableWithinAt_partialV hr2 hs.2.1 hp
  have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dg : DifferentiableWithinAt ℝ (bondiGamma D O r) D p := by
    change DifferentiableWithinAt ℝ (fun q => O q / partialV D r q) D p
    have di : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := drv.inv hv
    have dm : DifferentiableWithinAt ℝ (fun q => O q * (partialV D r q)⁻¹) D p := by fun_prop
    simpa only [div_eq_mul_inv] using dm
  have dp := (radial_scalar_differentiable hs.2.1 hr3 hs.2.2.2.2.1 hp hv).1
  have heq : EqOn (radial D r (bondiGamma D O r))
      (fun q => bondiGamma D O r q * r q * (radial D r phi q) ^ 2) D := by
    intro q hq
    by_cases hqv : partialV D r q = 0
    · simp [radial, hqv]
    · exact endpoint_gamma_one hs hq hqv
  rw [Calc.partialV_congr heq hp]
  have hDp := hs.2.1 p hp
  simp (disch := first | assumption | fun_prop) only
    [DoubleNull.partialV_mul, DoubleNull.partialV_sq]
  ring

/-- S2-SLOPE-E calculus (BDFAM-CLOSE section 2.2): the second-radial
gamma slope follows by differentiating the proved second identity.
All regularity and nonvanishing hypotheses are local to the evaluation. -/
theorem outgoing_gamma_two {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {Lambda : ℝ} (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    partialV D (radial D r (radial D r (bondiGamma D O r))) p =
      partialV D (radial D r (bondiGamma D O r)) p * r p * (radial D r phi p) ^ 2 +
      radial D r (bondiGamma D O r) p * partialV D r p * (radial D r phi p) ^ 2 +
      2 * radial D r (bondiGamma D O r) p * r p * radial D r phi p * partialV D (radial D r phi) p +
      partialV D (bondiGamma D O r) p * (radial D r phi p) ^ 2 +
      2 * bondiGamma D O r p * radial D r phi p * partialV D (radial D r phi) p +
      2 * partialV D (bondiGamma D O r) p * r p * radial D r phi p * radial D r (radial D r phi) p +
      2 * bondiGamma D O r p * partialV D r p * radial D r phi p * radial D r (radial D r phi) p +
      2 * bondiGamma D O r p * r p * partialV D (radial D r phi) p * radial D r (radial D r phi) p +
      2 * bondiGamma D O r p * r p * radial D r phi p * partialV D (radial D r (radial D r phi)) p := by
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have dr := hr3.differentiableOn (by norm_num) p hp
  have drv := DoubleNull.differentiableWithinAt_partialV hr2 hs.2.1 hp
  have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dg : DifferentiableWithinAt ℝ (bondiGamma D O r) D p := by
    change DifferentiableWithinAt ℝ (fun q => O q / partialV D r q) D p
    have di : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := drv.inv hv
    have dm : DifferentiableWithinAt ℝ (fun q => O q * (partialV D r q)⁻¹) D p := by fun_prop
    simpa only [div_eq_mul_inv] using dm
  obtain ⟨dp, dq⟩ := radial_scalar_differentiable hs.2.1 hr3 hs.2.2.2.2.1 hp hv
  have heq1 : EqOn (radial D r (bondiGamma D O r))
      (fun q => bondiGamma D O r q * r q * (radial D r phi q) ^ 2) D := by
    intro q hq
    by_cases hqv : partialV D r q = 0
    · simp [radial, hqv]
    · exact endpoint_gamma_one hs hq hqv
  have df : DifferentiableWithinAt ℝ (radial D r (bondiGamma D O r)) D p :=
    ((dg.mul dr).mul (dp.pow 2)).congr heq1 (heq1 hp)
  have heq : EqOn (radial D r (radial D r (bondiGamma D O r)))
      (fun q => radial D r (bondiGamma D O r) q * r q * (radial D r phi q) ^ 2 +
        bondiGamma D O r q * (radial D r phi q) ^ 2 +
        2 * bondiGamma D O r q * r q * radial D r phi q * radial D r (radial D r phi) q) D := by
    intro q hq
    by_cases hqv : partialV D r q = 0
    · simp [radial, hqv]
    · exact endpoint_gamma_two hs hq hqv
  rw [Calc.partialV_congr heq hp]
  exact outgoing_gamma_polynomial (hs.2.1 p hp) df dg dr dp dq

/-- S2-SLOPE-E calculus (BDFAM-CLOSE section 2.2): both positive
radial gamma-bar orders have outgoing slopes obtained from the landed
Bondi equation, with point-local Jacobian nonvanishing. -/
theorem outgoing_gammabar {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {Lambda : ℝ} (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hi : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    (hv : partialV D r p ≠ 0) :
    partialV D (radial D r (bondiGammabar D r)) p =
      -Lambda * (partialV D (bondiGamma D O r) p * r p +
        bondiGamma D O r p * partialV D r p) ∧
    partialV D (radial D r (radial D r (bondiGammabar D r))) p =
      -Lambda * (partialV D (bondiGamma D O r) p +
        partialV D r p * radial D r (bondiGamma D O r) p +
        r p * partialV D (radial D r (bondiGamma D O r)) p) := by
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have dr := hr3.differentiableOn (by norm_num) p hp
  have drv := DoubleNull.differentiableWithinAt_partialV hr2 hs.2.1 hp
  have dO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dg : DifferentiableWithinAt ℝ (bondiGamma D O r) D p := by
    change DifferentiableWithinAt ℝ (fun q => O q / partialV D r q) D p
    have di : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := drv.inv hv
    have dm : DifferentiableWithinAt ℝ (fun q => O q * (partialV D r q)⁻¹) D p := by fun_prop
    simpa only [div_eq_mul_inv] using dm
  have dp := (radial_scalar_differentiable hs.2.1 hr3 hs.2.2.2.2.1 hp hv).1
  have heqg : EqOn (radial D r (bondiGamma D O r))
      (fun q => bondiGamma D O r q * r q * (radial D r phi q) ^ 2) D := by
    intro q hq
    by_cases hqv : partialV D r q = 0
    · simp [radial, hqv]
    · exact endpoint_gamma_one hs hq hqv
  have df : DifferentiableWithinAt ℝ (radial D r (bondiGamma D O r)) D p :=
    ((dg.mul dr).mul (dp.pow 2)).congr heqg (heqg hp)
  have heq1 : EqOn (radial D r (bondiGammabar D r))
      (fun q => -Lambda * (bondiGamma D O r q * r q)) D := by
    intro q hq
    convert bdBondi_gammabar_radial hs hq (hi hq) using 1 <;> ring
  have heq2 : EqOn (radial D r (radial D r (bondiGammabar D r)))
      (fun q => -Lambda * (bondiGamma D O r q + r q * radial D r (bondiGamma D O r) q)) D := by
    intro q hq
    by_cases hqv : partialV D r q = 0
    · simp [radial, bondiGamma, hqv]
    · exact endpoint_gammabar_two hs hi hq hqv
  constructor
  · rw [Calc.partialV_congr heq1 hp,
      GT03.partialV_const_mul (g := fun q => bondiGamma D O r q * r q) (-Lambda) (hs.2.1 p hp) (dg.mul dr),
      DoubleNull.partialV_mul (hs.2.1 p hp) dg dr]
  · rw [Calc.partialV_congr heq2 hp,
      GT03.partialV_const_mul (g := fun q => bondiGamma D O r q + r q * radial D r (bondiGamma D O r) q) (-Lambda) (hs.2.1 p hp) (dg.add (dr.mul df)),
      DoubleNull.partialV_add (g := fun q => r q * radial D r (bondiGamma D O r) q)
        (hs.2.1 p hp) dg (dr.mul df),
      DoubleNull.partialV_mul (hs.2.1 p hp) dr df]
    ring

end CriticalCollapse.MiscBGB
