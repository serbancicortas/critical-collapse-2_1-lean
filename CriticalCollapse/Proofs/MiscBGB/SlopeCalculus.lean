module

public import CriticalCollapse.Proofs.MiscBGB.EndpointLibrary

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi

/-- S2-SLOPE-E calculus (BDFAM-CLOSE section 2.2): powers obey the
chain rule for the frozen outgoing derivative, including on the boundary. -/
theorem outgoing_pow {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p) (m : ℕ) :
    partialV D (fun q => f q ^ m) p = m * f p ^ (m - 1) * partialV D f p := by
  have h := hf.hasFDerivWithinAt.pow m
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (h.fderivWithin hD)
  simpa [partialV, mul_comm, mul_left_comm, mul_assoc] using he

/-- S2-SLOPE-E calculus (BDFAM-CLOSE section 2.2): the inverse
radial Jacobian requires nonvanishing only at the evaluated point. -/
theorem outgoing_inv {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hne : f p ≠ 0) :
    partialV D (fun q => (f q)⁻¹) p = -(f p)⁻¹ ^ 2 * partialV D f p := by
  have hc := (hasFDerivAt_inv' hne).comp_hasFDerivWithinAt p hf.hasFDerivWithinAt
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (hc.fderivWithin hD)
  simpa [partialV, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using he

/-- S2-SLOPE-E calculus (BDFAM-CLOSE section 2.2; arXiv v1 L.955–957):
the outgoing slope of the second radial scalar derivative follows from
C3 regularity and the quotient rule. No radial-third estimate is assumed. -/
theorem outgoing_radial_two {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hphi : ContDiffOn ℝ 3 phi D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hv : partialV D r p ≠ 0) :
    partialV D (radial D r (radial D r phi)) p =
      partialV D (partialV D (partialV D phi)) p * (partialV D r p)⁻¹ ^ 2 -
      3 * partialV D (partialV D phi) p * partialV D (partialV D r) p *
        (partialV D r p)⁻¹ ^ 3 -
      partialV D phi p * partialV D (partialV D (partialV D r)) p *
        (partialV D r p)⁻¹ ^ 3 +
      3 * partialV D phi p * (partialV D (partialV D r) p) ^ 2 *
        (partialV D r p)⁻¹ ^ 4 := by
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
  rw [Calc.partialV_congr heq hp,
    DoubleNull.partialV_sub (f := fun q => partialV D (partialV D phi) q * (partialV D r q)⁻¹ ^ 2)
      (g := fun q => partialV D (partialV D r) q * partialV D phi q * (partialV D r q)⁻¹ ^ 3)
      (hD p hp) (dp2.mul (di.pow 2)) ((dr2.mul dp1).mul (di.pow 3)),
    DoubleNull.partialV_mul (f := partialV D (partialV D phi))
      (g := fun q => (partialV D r q)⁻¹ ^ 2) (hD p hp) dp2 (di.pow 2),
    DoubleNull.partialV_mul (f := fun q => partialV D (partialV D r) q * partialV D phi q)
      (g := fun q => (partialV D r q)⁻¹ ^ 3) (hD p hp) (dr2.mul dp1) (di.pow 3),
    DoubleNull.partialV_mul (hD p hp) dr2 dp1,
    outgoing_pow (f := fun q => (partialV D r q)⁻¹) (hD p hp) di 2, outgoing_pow (f := fun q => (partialV D r q)⁻¹) (hD p hp) di 3,
    outgoing_inv (hD p hp) dr1 hv]
  norm_num
  ring

/-- S2-SLOPE-E calculus (BDFAM-CLOSE section 2.2): the direct
radial-null slope uses C3 scalar regularity and one quotient rule. -/
theorem outgoing_radial_null {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hphi : ContDiffOn ℝ 3 phi D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hv : partialV D r p ≠ 0) :
    partialV D (radial D r (partialU D phi)) p =
      partialV D (partialV D (partialU D phi)) p * (partialV D r p)⁻¹ -
      partialV D (partialU D phi) p * partialV D (partialV D r) p *
        (partialV D r p)⁻¹ ^ 2 := by
  unfold radial
  rw [outgoing_div (hD p hp)
    (DoubleNull.differentiableWithinAt_partialV (Calc.contDiffOn_partialU hD hphi) hD hp)
    (DoubleNull.differentiableWithinAt_partialV hr hD hp) hv]
  field_simp

end CriticalCollapse.MiscBGB
