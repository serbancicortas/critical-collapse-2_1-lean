module

public import CriticalCollapse.Proofs.BdFam.Families

@[expose] public section

namespace CriticalCollapse.BdFam

open Set Gt36 BdBondi

/-- Graph node BD-AT0, quotient rule (P65-BONDI-DIFFS L.125–130),
for the frozen within-domain outgoing derivative. -/
theorem outgoing_div {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hg : DifferentiableWithinAt ℝ g D p) (hne : g p ≠ 0) :
    partialV D (fun q => f q / g q) p =
      (partialV D f p * g p - f p * partialV D g p) / (g p) ^ 2 := by
  have he : (fun q => f q / g q) = (fun q => f q * (g q)⁻¹) := by funext q; rw [div_eq_mul_inv]
  have hinv : partialV D (fun q => (g q)⁻¹) p =
      -(g p)⁻¹ ^ 2 * partialV D g p := by
    have hc := (hasFDerivAt_inv' hne).comp_hasFDerivWithinAt p hg.hasFDerivWithinAt
    have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (hc.fderivWithin hD)
    simpa [partialV, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hv
  rw [he, DoubleNull.partialV_mul (f := f) (g := fun q => (g q)⁻¹) hD hf (hg.inv hne), hinv]
  field_simp
  ring

/-- Graph node BD-AT0, second radial scalar formula (arXiv v1 L.956,
P65-BONDI-DIFFS L.126–127), in the source double-null chart. -/
theorem endpoint_radial_two {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hphi : ContDiffOn ℝ 2 phi D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    radial D r (radial D r phi) p =
      partialV D (partialV D phi) p * (partialV D r p)⁻¹ ^ 2 -
      partialV D (partialV D r) p * partialV D phi p * (partialV D r p)⁻¹ ^ 3 := by
  unfold radial
  rw [outgoing_div (hD p hp)
    (DoubleNull.differentiableWithinAt_partialV hphi hD hp)
    (DoubleNull.differentiableWithinAt_partialV hr hD hp) hv]
  field_simp

/-- Graph node BD-AT0, first radial lapse identity (P65-BONDI-DIFFS
L.128): multiply the landed logarithmic Bondi identity by gamma. -/
theorem endpoint_gamma_one {D : Set (ℝ × ℝ)} {Omega2 r phi : ℝ × ℝ → ℝ}
    {Lambda : ℝ} (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    radial D r (bondiGamma D Omega2 r) p =
      bondiGamma D Omega2 r p * r p * (radial D r phi p) ^ 2 := by
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hO : ContDiffOn ℝ 1 Omega2 D := hsol.2.2.1.of_le (by norm_num)
  have dO : DifferentiableWithinAt ℝ Omega2 D p := hO.differentiableOn (by norm_num) p hp
  have dRv := DoubleNull.differentiableWithinAt_partialV hr hsol.2.1 hp
  have dg : DifferentiableWithinAt ℝ (bondiGamma D Omega2 r) D p := by
    have di : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := dRv.inv hv
    have dm : DifferentiableWithinAt ℝ (fun q => Omega2 q * (partialV D r q)⁻¹) D p := by fun_prop
    change DifferentiableWithinAt ℝ (fun q => Omega2 q / partialV D r q) D p
    simpa only [div_eq_mul_inv] using dm
  have hgne : bondiGamma D Omega2 r p ≠ 0 :=
    div_ne_zero (hsol.2.2.2.2.2.1 p hp).ne' hv
  have hlog := GT03.partialV_log (hsol.2.1 p hp) dg hgne
  calc
    _ = bondiGamma D Omega2 r p * radial D r (fun q => Real.log (bondiGamma D Omega2 r q)) p := by
      unfold radial
      rw [hlog]
      field_simp
    _ = _ := by rw [bdBondi_logGamma hsol hp hv]; ring

/-- Graph node BD-AT0, twice-radial gamma identity (P65-BONDI-DIFFS
L.128): differentiate the proved first identity by the product rule. -/
theorem endpoint_gamma_two {D : Set (ℝ × ℝ)} {Omega2 r phi : ℝ × ℝ → ℝ}
    {Lambda : ℝ} (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    radial D r (radial D r (bondiGamma D Omega2 r)) p =
      radial D r (bondiGamma D Omega2 r) p * r p * (radial D r phi p) ^ 2 +
      bondiGamma D Omega2 r p * (radial D r phi p) ^ 2 +
      2 * bondiGamma D Omega2 r p * r p * radial D r phi p *
        radial D r (radial D r phi) p := by
  have hD := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 2 phi D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hO1 : ContDiffOn ℝ 1 Omega2 D := hsol.2.2.1.of_le (by norm_num)
  have hrv1 : ContDiffOn ℝ 1 (partialV D r) D := Calc.contDiffOn_partialV hD hr2
  have hphiR1 : ContDiffOn ℝ 1 (radial D r phi) D :=
    (Calc.contDiffOn_partialV hD hp2).div hrv1 hv
  have dr := hr2.differentiableOn (by norm_num) p hp
  have dg : DifferentiableWithinAt ℝ (bondiGamma D Omega2 r) D p :=
    (hO1.div hrv1 hv).differentiableOn (by norm_num) p hp
  have dpr := hphiR1.differentiableOn (by norm_num) p hp
  rw [radial_congr (fun q hq => endpoint_gamma_one hsol hq (hv q hq)) hp]
  rw [radial_mul (f := fun q => bondiGamma D Omega2 r q * r q)
    (g := fun q => (radial D r phi q) ^ 2) (hD p hp) (dg.mul dr) (dpr.pow 2),
    radial_mul (f := bondiGamma D Omega2 r) (g := r) (hD p hp) dg dr]
  have hsq : radial D r (fun q => (radial D r phi q) ^ 2) p =
      2 * radial D r phi p * radial D r (radial D r phi) p := by
    change partialV D (fun q => (radial D r phi q) ^ 2) p / partialV D r p = _
    rw [DoubleNull.partialV_sq (hD p hp) dpr]
    unfold radial
    ring
  rw [hsq, show radial D r r p = 1 from div_self (hv p hp)]
  ring

end CriticalCollapse.BdFam
