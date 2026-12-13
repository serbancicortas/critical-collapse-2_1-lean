module

public import CriticalCollapse.Proofs.MiscBGB.Families
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi

/-- Graph node BD-AT0, weighted product bookkeeping (P65-BONDI-DIFFS
L.125–130): multiply two source endpoint estimates with real exponents. -/
theorem weighted_mul {U x y A B p q : ℝ} (hU : 0 < U)
    (hx : |x| ≤ A * U ^ p) (hy : |y| ≤ B * U ^ q) :
    |x * y| ≤ (A * B) * U ^ (p + q) := by
  rw [abs_mul]
  calc
    _ ≤ (A * U ^ p) * (B * U ^ q) :=
      mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    _ = _ := by rw [Real.rpow_add hU]; ring

/-- Graph node BD-AT0, weighted powers (P65-BONDI-DIFFS L.125–130). -/
theorem weighted_pow {U x A p : ℝ} (hU : 0 < U) (hx : |x| ≤ A * U ^ p) (m : ℕ) :
    |x ^ m| ≤ A ^ m * U ^ (p * m) := by
  rw [abs_pow]
  have h := pow_le_pow_left₀ (abs_nonneg x) hx m
  rwa [mul_pow, ← Real.rpow_mul_natCast hU.le] at h

/-- Graph node BD-AT0, common-weight addition (P65-BONDI-DIFFS L.125–130). -/
theorem weighted_add {U x y A B p : ℝ}
    (hx : |x| ≤ A * U ^ p) (hy : |y| ≤ B * U ^ p) :
    |x + y| ≤ (A + B) * U ^ p := by
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))

/-- Graph node BD-AT0, common-weight subtraction (P65-BONDI-DIFFS L.125–130). -/
theorem weighted_sub {U x y A B p : ℝ}
    (hx : |x| ≤ A * U ^ p) (hy : |y| ≤ B * U ^ p) :
    |x - y| ≤ (A + B) * U ^ p := by
  exact (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))

/-- Graph node BD-AT0, removal of the source square-root radius weight
(arXiv v1 L.1801, P65-BONDI-DIFFS L.125): radius comparability converts
the printed weighted second-scalar bound to its endpoint power. -/
theorem remove_sqrt_radius_weight {U R X M p : ℝ} (hU : 0 < U) (hM : 1 ≤ M)
    (hR : M⁻¹ * U ≤ R)
    (hweighted : |Real.sqrt R * X| ≤ M * U ^ (p + 1 / 2)) :
    |X| ≤ M ^ 2 * U ^ p := by
  have hM0 : 0 < M := by linarith
  have hR0 : 0 < R := (by positivity : 0 < M⁻¹ * U).trans_le hR
  have hMU : U ≤ M * R := by
    have h := mul_le_mul_of_nonneg_left hR hM0.le
    field_simp at h
    nlinarith
  have hsq : (U ^ (1 / 2 : ℝ)) ^ 2 = U := by
    rw [← Real.rpow_mul_natCast hU.le]
    norm_num
  have hroot : U ^ (1 / 2 : ℝ) ≤ M * Real.sqrt R := by
    have hs : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR0.le
    have hnon : 0 ≤ U ^ (1 / 2 : ℝ) := by positivity
    have hnon2 : 0 ≤ M * Real.sqrt R := by positivity
    have hMR : M * R ≤ M ^ 2 * R := by nlinarith
    nlinarith
  have hweighted' : Real.sqrt R * |X| ≤ M * U ^ (p + 1 / 2) := by
    simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg R)] using hweighted
  have h1 := mul_le_mul_of_nonneg_right hroot (abs_nonneg X)
  have h2 := mul_le_mul_of_nonneg_left hweighted' hM0.le
  have hhalf : 0 < U ^ (1 / 2 : ℝ) := by positivity
  have he : M ^ 2 * U ^ (p + 1 / 2) = (M ^ 2 * U ^ p) * U ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add hU]
    ring
  apply (mul_le_mul_iff_left₀ hhalf).mp
  nlinarith [he]

/-- Graph node BD-AT0, complete background endpoint arithmetic
(P65-BONDI-DIFFS L.125–130). The primitive endpoint estimates and the
proved conversion identities imply all eight k-family weights. The
coefficients depend only on the input bound M and Lambda. -/
theorem endpoint_scalar_bounds {U a M Lambda R G iv p1 p2 r2 pu
    pr1 pr2 gr1 gr2 br1 br2 nr1 : ℝ} (hU : 0 < U)
    (hR : |R| ≤ M * U ^ (1 : ℝ)) (hG : |G| ≤ M * U ^ (-2 : ℝ))
    (hiv : |iv| ≤ M * U ^ (-a - 2))
    (hp1 : |p1| ≤ M * U ^ (a + 1))
    (hp2 : |p2| ≤ M * U ^ (2 * a + 2))
    (hr2 : |r2| ≤ M * U ^ (2 * a + 3)) (hpu : |pu| ≤ M * U ^ a)
    (epr1 : pr1 = p1 * iv) (epr2 : pr2 = p2 * iv ^ 2 - r2 * p1 * iv ^ 3)
    (egr1 : gr1 = G * R * pr1 ^ 2)
    (egr2 : gr2 = gr1 * R * pr1 ^ 2 + G * pr1 ^ 2 + 2 * G * R * pr1 * pr2)
    (ebr1 : br1 = -Lambda * G * R) (ebr2 : br2 = -Lambda * (G + R * gr1))
    (enr1 : nr1 = pu * iv) :
    |pr1| ≤ M ^ 2 * U ^ (-1 : ℝ) ∧
    |pr2| ≤ (M ^ 3 + M ^ 5) * U ^ (-2 : ℝ) ∧
    |gr1| ≤ M ^ 6 * U ^ (-3 : ℝ) ∧
    |gr2| ≤ (M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)) * U ^ (-4 : ℝ) ∧
    |br1| ≤ (|Lambda| * M ^ 2) * U ^ (-1 : ℝ) ∧
    |br2| ≤ (|Lambda| * (M + M ^ 7)) * U ^ (-2 : ℝ) ∧
    |nr1| ≤ M ^ 2 * U ^ (-2 : ℝ) := by
  have hpr1 : |pr1| ≤ M ^ 2 * U ^ (-1 : ℝ) := by
    rw [epr1]
    convert weighted_mul hU hp1 hiv using 1 <;> ring_nf
  have hiv2 := weighted_pow hU hiv 2
  have hiv3 := weighted_pow hU hiv 3
  have hpr2 : |pr2| ≤ (M ^ 3 + M ^ 5) * U ^ (-2 : ℝ) := by
    have ht1 : |p2 * iv ^ 2| ≤ M ^ 3 * U ^ (-2 : ℝ) := by
      convert weighted_mul hU hp2 hiv2 using 1 <;> ring_nf
    have ht2 : |r2 * p1 * iv ^ 3| ≤ M ^ 5 * U ^ (-2 : ℝ) := by
      convert weighted_mul hU (weighted_mul hU hr2 hp1) hiv3 using 1 <;> ring_nf
    rw [epr2]
    exact weighted_sub ht1 ht2
  have hpr1sq := weighted_pow hU hpr1 2
  have hgr1 : |gr1| ≤ M ^ 6 * U ^ (-3 : ℝ) := by
    rw [egr1]
    convert weighted_mul hU (weighted_mul hU hG hR) hpr1sq using 1 <;> ring_nf
  have hgr2 : |gr2| ≤ (M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)) * U ^ (-4 : ℝ) := by
    have ht1 : |gr1 * R * pr1 ^ 2| ≤ M ^ 11 * U ^ (-4 : ℝ) := by
      convert weighted_mul hU (weighted_mul hU hgr1 hR) hpr1sq using 1 <;> ring_nf
    have ht2 : |G * pr1 ^ 2| ≤ M ^ 5 * U ^ (-4 : ℝ) := by
      convert weighted_mul hU hG hpr1sq using 1 <;> ring_nf
    have ht3 : |2 * G * R * pr1 * pr2| ≤ (2 * M ^ 4 * (M ^ 3 + M ^ 5)) * U ^ (-4 : ℝ) := by
      have h := weighted_mul hU (weighted_mul hU (weighted_mul hU hG hR) hpr1) hpr2
      have htwo : |(2 : ℝ)| ≤ 2 * U ^ (0 : ℝ) := by norm_num
      convert weighted_mul hU htwo h using 1 <;> ring_nf
    rw [egr2]
    exact weighted_add (weighted_add ht1 ht2) ht3
  have hLambda : |-Lambda| ≤ |Lambda| * U ^ (0 : ℝ) := by simp
  have hbr1 : |br1| ≤ (|Lambda| * M ^ 2) * U ^ (-1 : ℝ) := by
    rw [ebr1]
    convert weighted_mul hU (weighted_mul hU hLambda hG) hR using 1 <;> ring_nf
  have hbr2 : |br2| ≤ (|Lambda| * (M + M ^ 7)) * U ^ (-2 : ℝ) := by
    have ht : |R * gr1| ≤ M ^ 7 * U ^ (-2 : ℝ) := by
      convert weighted_mul hU hR hgr1 using 1 <;> ring_nf
    rw [ebr2]
    convert weighted_mul hU hLambda (weighted_add hG ht) using 1 <;> ring_nf
  have hnr : |nr1| ≤ M ^ 2 * U ^ (-2 : ℝ) := by
    rw [enr1]
    convert weighted_mul hU hpu hiv using 1 <;> ring_nf
  exact ⟨hpr1, hpr2, hgr1, hgr2, hbr1, hbr2, hnr⟩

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
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    radial D r (radial D r (bondiGamma D Omega2 r)) p =
      radial D r (bondiGamma D Omega2 r) p * r p * (radial D r phi p) ^ 2 +
      bondiGamma D Omega2 r p * (radial D r phi p) ^ 2 +
      2 * bondiGamma D Omega2 r p * r p * radial D r phi p *
        radial D r (radial D r phi) p := by
  have hD := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 2 phi D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hO1 : ContDiffOn ℝ 1 Omega2 D := hsol.2.2.1.of_le (by norm_num)
  have dr := hr2.differentiableOn (by norm_num) p hp
  have drv := DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have dO : DifferentiableWithinAt ℝ Omega2 D p :=
    hO1.differentiableOn (by norm_num) p hp
  have dg : DifferentiableWithinAt ℝ (bondiGamma D Omega2 r) D p := by
    change DifferentiableWithinAt ℝ (fun q => Omega2 q / partialV D r q) D p
    have di : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := drv.inv hv
    have dm : DifferentiableWithinAt ℝ (fun q => Omega2 q * (partialV D r q)⁻¹) D p := by fun_prop
    simpa only [div_eq_mul_inv] using dm
  have dpr : DifferentiableWithinAt ℝ (radial D r phi) D p := by
    change DifferentiableWithinAt ℝ (fun q => partialV D phi q / partialV D r q) D p
    have di : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := drv.inv hv
    have dpv := DoubleNull.differentiableWithinAt_partialV hp2 hD hp
    have dm : DifferentiableWithinAt ℝ (fun q => partialV D phi q * (partialV D r q)⁻¹) D p := by fun_prop
    simpa only [div_eq_mul_inv] using dm
  have heq : EqOn (radial D r (bondiGamma D Omega2 r))
      (fun q => bondiGamma D Omega2 r q * r q * (radial D r phi q) ^ 2) D := by
    intro q hq
    by_cases hvq : partialV D r q = 0
    · simp only [radial, hvq, div_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · exact endpoint_gamma_one hsol hq hvq
  rw [radial_congr heq hp]
  rw [radial_mul (f := fun q => bondiGamma D Omega2 r q * r q)
    (g := fun q => (radial D r phi q) ^ 2) (hD p hp) (dg.mul dr) (dpr.pow 2),
    radial_mul (f := bondiGamma D Omega2 r) (g := r) (hD p hp) dg dr]
  have hsq : radial D r (fun q => (radial D r phi q) ^ 2) p =
      2 * radial D r phi p * radial D r (radial D r phi) p := by
    change partialV D (fun q => (radial D r phi q) ^ 2) p / partialV D r p = _
    rw [DoubleNull.partialV_sq (hD p hp) dpr]
    unfold radial
    ring
  rw [hsq, show radial D r r p = 1 from div_self hv]
  ring

/-- S2-AT0-E local calculus (BDFAM-CLOSE section 2.3): the second
radial gamma-bar formula needs a nonzero Jacobian only at the point
where it is evaluated, rather than on the whole ambient solution. -/
theorem endpoint_gammabar_two {D : Set (ℝ × ℝ)} {Omega2 r phi : ℝ × ℝ → ℝ}
    {Lambda : ℝ} (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hi : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    (hv : partialV D r p ≠ 0) :
    radial D r (radial D r (bondiGammabar D r)) p =
      -Lambda * (bondiGamma D Omega2 r p + r p * radial D r (bondiGamma D Omega2 r) p) := by
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hO1 : ContDiffOn ℝ 1 Omega2 D := hsol.2.2.1.of_le (by norm_num)
  have dr := hr2.differentiableOn (by norm_num) p hp
  have drv := DoubleNull.differentiableWithinAt_partialV hr2 hsol.2.1 hp
  have dO : DifferentiableWithinAt ℝ Omega2 D p :=
    hO1.differentiableOn (by norm_num) p hp
  have dg : DifferentiableWithinAt ℝ (bondiGamma D Omega2 r) D p := by
    change DifferentiableWithinAt ℝ (fun q => Omega2 q / partialV D r q) D p
    have di : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := drv.inv hv
    have dm : DifferentiableWithinAt ℝ (fun q => Omega2 q * (partialV D r q)⁻¹) D p := by fun_prop
    simpa only [div_eq_mul_inv] using dm
  have heq : EqOn (radial D r (bondiGammabar D r))
      (fun q => -Lambda * (bondiGamma D Omega2 r q * r q)) D := by
    intro q hq
    by_cases hvq : partialV D r q = 0
    · simp only [radial, bondiGamma, hvq, div_zero, zero_mul, mul_zero]
    · convert bdBondi_gammabar_radial hsol hq (hi hq) using 1 <;> ring
  rw [radial_congr heq hp,
    radial_const_mul (f := fun q => bondiGamma D Omega2 r q * r q) (-Lambda) (hsol.2.1 p hp) (dg.mul dr),
    radial_mul (hsol.2.1 p hp) dg dr,
    show radial D r r p = 1 from div_self hv]
  ring

/-- Graph node BD-AT0, background half (P65-BONDI-DIFFS section 2.3):
derive all k-family endpoint bounds from the primitive background C0,
first scalar, second radius and second scalar rows. In particular, no
background endpoint k-family bound is assumed. -/
theorem endpoint_kFamily_bounds {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda a M : ℝ} {I : Set ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hi : D ⊆ closure (interior D))
    (hM : 1 ≤ M) (hu : ∀ u ∈ I, u < 0)
    (hDomain : ∀ u ∈ I, (u, 0) ∈ D)
    (hBackgroundC0 : ∀ u ∈ I,
      |r (u, 0)| ≤ M * |u| ∧ |bondiGamma D Omega2 r (u, 0)| ≤ M * |u| ^ (-2 : ℝ) ∧
      M⁻¹ * |u| ^ (a + 2) ≤ partialV D r (u, 0))
    (hBackgroundFirstDerivative : ∀ u ∈ I,
      |partialV D phi (u, 0)| ≤ M * |u| ^ (a + 1) ∧
      |partialV D (partialU D phi) (u, 0)| ≤ M * |u| ^ a)
    (hBackgroundRadiusSecond : ∀ u ∈ I,
      |partialV D (partialV D r) (u, 0)| ≤ M * |u| ^ (2 * a + 3))
    (hBackgroundScalarSecond : ∀ u ∈ I,
      |partialV D (partialV D phi) (u, 0)| ≤ M * |u| ^ (2 * a + 2)) :
    ∃ Cb : ℝ,
      Cb = 1 + M + M ^ 2 + (M ^ 3 + M ^ 5) + M ^ 6 +
        (M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)) +
        |Lambda| * M ^ 2 + |Lambda| * (M + M ^ 7) ∧
      0 < Cb ∧ ∀ u ∈ I, ∀ q : KFamily,
      |q.value D Omega2 r phi (u, 0)| ≤ Cb * |u| ^ (-q.weight) := by
  let G2 := M ^ 11 + M ^ 5 + 2 * M ^ 4 * (M ^ 3 + M ^ 5)
  let B1 := |Lambda| * M ^ 2
  let B2 := |Lambda| * (M + M ^ 7)
  let Cb := 1 + M + M ^ 2 + (M ^ 3 + M ^ 5) + M ^ 6 + G2 + B1 + B2
  have hM0 : 0 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  have hp2 : 0 ≤ M ^ 2 := by positivity
  have hp35 : 0 ≤ M ^ 3 + M ^ 5 := by positivity
  have hp6 : 0 ≤ M ^ 6 := by positivity
  have hg2 : 0 ≤ G2 := by dsimp [G2]; positivity
  have hb1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hb2 : 0 ≤ B2 := by dsimp [B2]; positivity
  have hCb : 0 < Cb := by dsimp [Cb]; linarith
  have hCM : M ≤ Cb := by dsimp [Cb]; linarith
  have hCP1 : M ^ 2 ≤ Cb := by dsimp [Cb]; linarith
  have hCP2 : M ^ 3 + M ^ 5 ≤ Cb := by dsimp [Cb]; linarith
  have hCG1 : M ^ 6 ≤ Cb := by dsimp [Cb]; linarith
  have hCG2 : G2 ≤ Cb := by dsimp [Cb]; linarith
  have hCB1 : B1 ≤ Cb := by dsimp [Cb]; linarith
  have hCB2 : B2 ≤ Cb := by dsimp [Cb]; linarith
  refine ⟨Cb, rfl, hCb, fun u huI q => ?_⟩
  have hU : 0 < |u| := abs_pos.mpr (hu u huI).ne
  have hp := hDomain u huI
  have hlow := (hBackgroundC0 u huI).2.2
  have hrv0 : 0 < partialV D r (u, 0) := (by positivity : 0 < M⁻¹ * |u| ^ (a + 2)).trans_le hlow
  have hiv : |(partialV D r (u, 0))⁻¹| ≤ M * |u| ^ (-a - 2) := by
    rw [abs_of_pos (inv_pos.mpr hrv0)]
    apply (inv_le_iff_one_le_mul₀ hrv0).2
    have he : (M⁻¹ * |u| ^ (a + 2)) * (M * |u| ^ (-a - 2)) = 1 := by
      calc
        _ = (M⁻¹ * M) * (|u| ^ (a + 2) * |u| ^ (-a - 2)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hMpos.ne', ← Real.rpow_add hU]; ring_nf; norm_num
    have h := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ M * |u| ^ (-a - 2))
    rw [he] at h
    nlinarith
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hphi2 : ContDiffOn ℝ 2 phi D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hbounds := endpoint_scalar_bounds hU
    (by simpa only [Real.rpow_one] using (hBackgroundC0 u huI).1)
    (hBackgroundC0 u huI).2.1 hiv
    (hBackgroundFirstDerivative u huI).1 (hBackgroundScalarSecond u huI)
    (hBackgroundRadiusSecond u huI) (hBackgroundFirstDerivative u huI).2
    (show radial D r phi (u, 0) = _ by simp only [radial, div_eq_mul_inv])
    (endpoint_radial_two hsol.2.1 hr2 hphi2 hp hrv0.ne')
    (endpoint_gamma_one hsol hp hrv0.ne') (endpoint_gamma_two hsol hp hrv0.ne')
    (bdBondi_gammabar_radial hsol hp (hi hp)) (endpoint_gammabar_two hsol hi hp hrv0.ne')
    (show radial D r (partialU D phi) (u, 0) = _ by simp only [radial, div_eq_mul_inv])
  obtain ⟨hpr1, hpr2, hgr1, hgr2, hbr1, hbr2, hnr1⟩ := hbounds
  have hG := ((hBackgroundC0 u huI).2.1).trans
    (mul_le_mul_of_nonneg_right hCM (by positivity : 0 ≤ |u| ^ (-2 : ℝ)))
  have hP1 := hpr1.trans (mul_le_mul_of_nonneg_right hCP1 (by positivity))
  have hP2 := hpr2.trans (mul_le_mul_of_nonneg_right hCP2 (by positivity))
  have hG1 := hgr1.trans (mul_le_mul_of_nonneg_right hCG1 (by positivity))
  have hG2 := hgr2.trans (mul_le_mul_of_nonneg_right hCG2 (by positivity))
  have hB1 := hbr1.trans (mul_le_mul_of_nonneg_right hCB1 (by positivity))
  have hB2 := hbr2.trans (mul_le_mul_of_nonneg_right hCB2 (by positivity))
  have hN1 := hnr1.trans (mul_le_mul_of_nonneg_right hCP1 (by positivity))
  cases q with
  | gamma i =>
    fin_cases i
    · simpa [KFamily.value, KFamily.weight] using hG
    · norm_num [KFamily.value, KFamily.weight] at hG1 ⊢; exact hG1
    · norm_num [KFamily.value, KFamily.weight, Function.iterate_succ_apply'] at hG2 ⊢; exact hG2
  | gammabar j =>
    fin_cases j
    · simpa [KFamily.value, KFamily.weight] using hB1
    · norm_num [KFamily.value, KFamily.weight, Function.iterate_succ_apply'] at hB2 ⊢; exact hB2
  | scalar j =>
    fin_cases j
    · simpa [KFamily.value, KFamily.weight] using hP1
    · norm_num [KFamily.value, KFamily.weight, Function.iterate_succ_apply'] at hP2 ⊢; exact hP2
  | radialNull => simpa [KFamily.value, KFamily.weight] using hN1


end CriticalCollapse.MiscBGB
