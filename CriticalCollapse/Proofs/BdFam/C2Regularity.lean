module

public import CriticalCollapse.Proofs.BdFam.SourceRegularity
public import CriticalCollapse.Proofs.BdFam.EndpointIdentities

@[expose] public section

namespace CriticalCollapse.BdFam.C2

open Set Gt36 BdBondi MeasureTheory intervalIntegral Source

/-- Graph node BD-DEC (P65-BONDI-DIFFS L.97–99): the radial quotient
loses one derivative of each of its two source fields. -/
theorem radial_regular {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ} {m : ℕ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ (m + 1 : ℕ) r D)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) :
    ContDiffOn ℝ m (radial D r f) D := by
  exact (Calc.contDiffOn_partialV hD hf).div (Calc.contDiffOn_partialV hD hr) hv

/-- Graph node BD-AT0, first radial lapse identity (P65-BONDI-DIFFS
L.128): multiply the landed logarithmic Bondi identity by gamma. -/
theorem endpoint_gamma_one {D : Set (ℝ × ℝ)} {Omega2 r phi : ℝ × ℝ → ℝ}
    {Lambda : ℝ} (hsol : IsDoubleNullSolution 2 Lambda D Omega2 r phi)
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
    {Lambda : ℝ} (hsol : IsDoubleNullSolution 2 Lambda D Omega2 r phi)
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

/-- Graph node BD-DEC (P65-BONDI-DIFFS L.97–102; STRIP2-CLOSE 4.6).
C3 scalar/radius and a C2 solution suffice for every actual k-family to
be C1. The gamma and gamma-bar families use their field-equation
identities rather than imposing C4 radius or C3 lapse in this chart. -/
theorem kFamily_regular {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hsol : IsDoubleNullSolution 2 Lambda D Omega2 r phi)
    (hi : D ⊆ closure (interior D))
    (hphi3 : ContDiffOn ℝ 3 phi D)
    (hv : ∀ p ∈ D, 0 < partialV D r p) (q : KFamily) :
    ContDiffOn ℝ 1 (q.value D Omega2 r phi) D := by
  have hD := hsol.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r D := hr3.of_le (by norm_num)
  have hv0 : ∀ p ∈ D, partialV D r p ≠ 0 := fun p hp => (hv p hp).ne'
  have hg2 : ContDiffOn ℝ 2 (bondiGamma D Omega2 r) D :=
    hsol.2.2.1.div (Calc.contDiffOn_partialV hD hr3) hv0
  have hg1 : ContDiffOn ℝ 1 (bondiGamma D Omega2 r) D := hg2.of_le (by norm_num)
  have hgr1 : ContDiffOn ℝ 1 (radial D r (bondiGamma D Omega2 r)) D :=
    radial_regular hD hr2 hg2 hv0
  have hpr2 : ContDiffOn ℝ 2 (radial D r phi) D := radial_regular hD hr3 hphi3 hv0
  have hpr1 : ContDiffOn ℝ 1 (radial D r phi) D := hpr2.of_le (by norm_num)
  have hprr1 : ContDiffOn ℝ 1 (radial D r (radial D r phi)) D :=
    radial_regular hD hr2 hpr2 hv0
  have hn2 : ContDiffOn ℝ 2 (partialU D phi) D := Calc.contDiffOn_partialU hD hphi3
  have hn1 : ContDiffOn ℝ 1 (radial D r (partialU D phi)) D := radial_regular hD hr2 hn2 hv0
  have hgrr1 : ContDiffOn ℝ 1 (radial D r (radial D r (bondiGamma D Omega2 r))) D := by
    have h := (((hgr1.mul hr1).mul (hpr1.pow 2)).add (hg1.mul (hpr1.pow 2))).add
      ((((contDiffOn_const (c := (2 : ℝ))).mul hg1).mul hr1).mul hpr1 |>.mul hprr1)
    apply h.congr
    intro p hp
    exact endpoint_gamma_two hsol hv0 hp
  have hbar1 : ContDiffOn ℝ 1 (radial D r (bondiGammabar D r)) D := by
    have h : ContDiffOn ℝ 1 (fun p => -Lambda * bondiGamma D Omega2 r p * r p) D :=
      (contDiffOn_const.mul hg1).mul hr1
    exact h.congr (fun p hp => bdBondi_gammabar_radial hsol hp (hi hp))
  have hbar2 : ContDiffOn ℝ 1 (radial D r (radial D r (bondiGammabar D r))) D := by
    have h : ContDiffOn ℝ 1 (fun p => -Lambda *
        (bondiGamma D Omega2 r p + r p * radial D r (bondiGamma D Omega2 r) p)) D :=
      contDiffOn_const.mul (hg1.add (hr1.mul hgr1))
    exact h.congr (fun p hp => bdBondi_gammabar_radial_two hsol hi hv0 hp)
  cases q with
  | gamma i =>
    fin_cases i
    · exact hg1
    · exact hgr1
    · exact hgrr1
  | gammabar j =>
    fin_cases j
    · exact hbar1
    · exact hbar2
  | scalar j =>
    fin_cases j
    · exact hpr1
    · exact hprr1
  | radialNull => exact hn1

/-- Graph node BD-DEC (P65-BONDI-DIFFS L.97–102): the actual eight
families have the pairing-free endpoint decomposition under the literal
renormalized-strip regularity of STRIP2-CLOSE section 4.6. -/
theorem bdDec_kFamily {D De : Set (ℝ × ℝ)}
    {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u ae a be b eps : ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hsole : IsDoubleNullSolution 2 Lambda De Omega2e re phie)
    (hie : De ⊆ closure (interior De)) (hphi3 : ContDiffOn ℝ 3 phie De)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hve : ∀ p ∈ De, 0 < partialV De re p)
    (hae : ae ≤ be) (ha : a ≤ b) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D)
    (hDomaine : ∀ x ∈ Icc ae be, (u, x) ∈ De) :
    ∀ q : KFamily,
      |q.value De Omega2e re phie (u, be) - q.scale eps * q.value D Omega2 r phi (u, b)| ≤
      |q.value De Omega2e re phie (u, ae) - q.scale eps * q.value D Omega2 r phi (u, a)| +
      (∫ x in ae..be, |partialV De (q.value De Omega2e re phie) (u, x)|) +
      ∫ x in a..b, |partialV D (q.value D Omega2 r phi) (u, x)| := by
  intro q
  exact BdFam.bdDec_of_inputs hae ha (scale_abs_le_one q heps heps1)
    (chart_slice_REG hae hsole.2.1 hDomaine (kFamily_regular hsole hie hphi3 hve q))
    (chart_slice_REG ha hsol.2.1 hDomain (Source.kFamily_regular hsol hv q))

end CriticalCollapse.BdFam.C2
