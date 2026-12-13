module

public import CriticalCollapse.Proofs.O2Chain.Transport
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-D2 (RR-O2 §8.2): the Bondi radial operator
`D=(d_v r)⁻¹ d_v` at fixed u, expressed with the frozen null partial. -/
noncomputable def bondiRadial (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := partialV D f p / partialV D r p

/-- Graph node O2-D2 (RR-O2 §8.2): the commutator of the ingoing
null derivative with the Bondi radial operator follows from the radius wave
equation. Schwarz symmetry uses accumulation by the domain interior. -/
theorem o2D2_radialCommutator
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hf : ContDiffOn ℝ 2 f D) (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hrv : partialV D r p ≠ 0) :
    partialU D (bondiRadial D r f) p =
      bondiRadial D r (partialU D f) p -
        (Λ / 2) * Model2.renormLapse D Ω2 r p * r p * bondiRadial D r f p := by
  unfold bondiRadial
  rw [Cont180.partialU_div' (hSol.2.1 p hp) hrv
    (differentiableWithinAt_partialV hf hSol.2.1 hp) (Cont180.dn_dA hSol hp)]
  rw [partialU_partialV_comm hf hSol.2.1 hp hpi]
  have hw := (hSol.2.2.2.2.2.2 p hp).2.1
  have hwr : partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 := by linarith
  rw [hwr]
  unfold Model2.renormLapse
  field_simp
  <;> ring

/-- Graph node O2-D2 (RR-O2 §8.2): the first Bondi radial scalar
derivative obeys its exact ingoing transport equation on a genuine solution. -/
theorem o2D2_firstRadialTransport
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hr : r p ≠ 0) (hrv : partialV D r p ≠ 0) :
    partialU D (bondiRadial D r φ) p =
      -(partialU D r p / (2 * r p) + (Λ / 2) * Model2.renormLapse D Ω2 r p * r p) *
        bondiRadial D r φ p - partialU D φ p / (2 * r p) := by
  unfold bondiRadial
  rw [Cont180.partialU_div' (hSol.2.1 p hp) hrv
    (Cont180.dn_dφv hSol hp) (Cont180.dn_dA hSol hp)]
  obtain ⟨hwφ, hwr, _⟩ := hSol.2.2.2.2.2.2 p hp
  have h1 : partialU D (partialV D φ) p =
      (-(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p) /
        (2 * r p) := (eq_div_iff (mul_ne_zero (by norm_num) hr)).mpr (by linarith)
  have h2 : partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 := by linarith
  rw [h1, h2]
  unfold Model2.renormLapse
  field_simp
  <;> ring

/-- Graph node O2-D2 (RR-O2 §8.2): the radial lapse equation
`D gamma = gamma r (D phi)^2` uses the actual Raychaudhuri identity. -/
theorem o2D2_radialLapse
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hrv : partialV D r p ≠ 0) :
    bondiRadial D r (Model2.renormLapse D Ω2 r) p =
      Model2.renormLapse D Ω2 r p * r p * (bondiRadial D r φ p) ^ 2 := by
  have hd : DifferentiableWithinAt ℝ (Model2.renormLapse D Ω2 r) D p :=
    Cont180.dwa_div (Cont180.dn_dΩ hSol hp) (Cont180.dn_dA hSol hp) hrv
  have hγ : Model2.renormLapse D Ω2 r p ≠ 0 :=
    div_ne_zero (hSol.2.2.2.2.2.1 p hp).ne' hrv
  have hlog := Ident.pDvLogGamma_fst hSol hp hrv
  rw [GT03.partialV_log (hSol.2.1 p hp) hd hγ] at hlog
  unfold bondiRadial
  field_simp [hγ, hrv] at hlog ⊢
  nlinarith [hlog]

/-- Graph node O2-D2 (RR-O2 §8.2): at fixed v, radius and outgoing
radius derivative decrease along the ingoing segment. These are the endpoint
inequalities used in the propagator estimate. -/
theorem o2D2_segmentMonotonicity
    {Λ a b v : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hΛ : Λ < 0) (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D)
    (hr : ∀ t ∈ Icc a b, 0 ≤ r (t, v))
    (hru : ∀ t ∈ Icc a b, partialU D r (t, v) ≤ 0) :
    r (b, v) ≤ r (a, v) ∧ partialV D r (b, v) ≤ partialV D r (a, v) := by
  have hmap : MapsTo (fun t => (t, v)) (Icc a b) D := hseg
  have hline : ContinuousOn (fun t : ℝ => (t, v)) (Icc a b) := by fun_prop
  have hreg : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hrvreg : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (n := 1) hreg hSol.2.1
  have hrucont := (contDiffOn_partialU (n := 1) hreg hSol.2.1).continuousOn.comp hline hmap
  have hruvcont := (contDiffOn_partialU (n := 0) hrvreg hSol.2.1).continuousOn.comp hline hmap
  have hint1 := hrucont.intervalIntegrable_of_Icc (μ := volume) hab
  have hint2 := hruvcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hnonpos (t : ℝ) (ht : t ∈ Icc a b) : partialU D (partialV D r) (t, v) ≤ 0 := by
    have heq := (hSol.2.2.2.2.2.2 (t, v) (hseg t ht)).2.1
    have hprod : Λ * Ω2 (t, v) * r (t, v) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hSol.2.2.2.2.2.1 _ (hseg t ht)).le) (hr t ht)
    linarith
  have heq1 := Energy2.integral_partialU_segment hSol.2.1 (hreg.of_le (by norm_num))
    (a := a) (b := b) (V := v) (by simpa only [uIcc_of_le hab] using hseg)
  have heq2 := Energy2.integral_partialU_segment hSol.2.1 hrvreg
    (a := a) (b := b) (V := v) (by simpa only [uIcc_of_le hab] using hseg)
  have hi1 : (∫ t in a..b, partialU D r (t, v)) ≤ 0 := by
    simpa using (intervalIntegral.integral_mono_on (g := fun _ => (0 : ℝ))
      hab hint1 intervalIntegrable_const hru)
  have hi2 : (∫ t in a..b, partialU D (partialV D r) (t, v)) ≤ 0 := by
    simpa using (intervalIntegral.integral_mono_on (g := fun _ => (0 : ℝ))
      hab hint2 intervalIntegrable_const hnonpos)
  constructor <;> linarith

/-- Graph node O2-D2 (RR-O2 §8.2): the coefficient of the first
radial transport equation, denoted P in the derivation. -/
noncomputable def bondiFirstCoefficient (Λ : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU D r p / (2 * r p) + (Λ / 2) * Model2.renormLapse D Ω2 r p * r p

/-- Graph node O2-D2 (RR-O2 §8.2): differentiate the actual first
transport coefficient in the radial direction. This is the printed DP
identity, including its factor 3 Lambda/4. -/
theorem o2D2_coefficientRadial
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) (hr : r p ≠ 0) (hrv : partialV D r p ≠ 0) :
    bondiRadial D r (bondiFirstCoefficient Λ D Ω2 r) p =
      (3 * Λ / 4) * Model2.renormLapse D Ω2 r p +
        (Λ / 2) * Model2.renormLapse D Ω2 r p * r p ^ 2 * (bondiRadial D r φ p) ^ 2 -
        partialU D r p / (2 * r p ^ 2) := by
  have hU := hSol.2.1 p hp
  have hdR := Cont180.dn_dr hSol hp
  have hdRU := Cont180.dn_dB hSol hp
  have hdG : DifferentiableWithinAt ℝ (Model2.renormLapse D Ω2 r) D p :=
    Cont180.dwa_div (Cont180.dn_dΩ hSol hp) (Cont180.dn_dA hSol hp) hrv
  have hdDen : DifferentiableWithinAt ℝ (fun q => 2 * r q) D p := hdR.const_mul 2
  have hdA : DifferentiableWithinAt ℝ (fun q => partialU D r q / (2 * r q)) D p :=
    Cont180.dwa_div hdRU hdDen (mul_ne_zero (by norm_num) hr)
  have hdB : DifferentiableWithinAt ℝ
      (fun q => (Λ / 2) * Model2.renormLapse D Ω2 r q * r q) D p :=
    (hdG.const_mul (Λ / 2)).mul hdR
  have hg := (div_eq_iff hrv).mp (o2D2_radialLapse hSol hp hrv)
  have hwave := Cont180.dn_r_comm hSol hp hpi
  change partialV D (bondiFirstCoefficient Λ D Ω2 r) p / partialV D r p = _
  unfold bondiFirstCoefficient
  rw [partialV_add hU hdA hdB,
    Cont180.partialV_div' hU (mul_ne_zero (by norm_num) hr) hdRU hdDen,
    GT03.partialV_const_mul 2 hU hdR,
    partialV_mul hU (hdG.const_mul (Λ / 2)) hdR,
    GT03.partialV_const_mul (Λ / 2) hU hdG, hg, hwave]
  unfold bondiRadial Model2.renormLapse
  field_simp
  <;> ring

/-- Graph node O2-D2 (RR-O2 §8.2): the radial derivative of the
ingoing scalar derivative is the wave-equation quotient. -/
theorem o2D2_radialIngoingScalar
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) (hr : r p ≠ 0) (hrv : partialV D r p ≠ 0) :
    bondiRadial D r (partialU D φ) p =
      -(partialU D r p * bondiRadial D r φ p + partialU D φ p) / (2 * r p) := by
  unfold bondiRadial
  rw [Cont180.dn_φ_comm hSol hp hpi]
  have hw := (hSol.2.2.2.2.2.2 p hp).1
  have hφ : partialU D (partialV D φ) p =
      (-(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p) /
        (2 * r p) := (eq_div_iff (mul_ne_zero (by norm_num) hr)).mpr (by linarith)
  rw [hφ]
  field_simp
  <;> ring

/-- Graph node O2-D2 (RR-O2 §8.2): the second Bondi radial scalar
derivative obeys the exact corrected transport equation. All derivatives,
including those at the domain boundary, are the frozen within-domain ones.
The two positivity conditions are the source's away-from-centre strip scope. -/
theorem o2D2_secondRadialTransport
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hr : ∀ q ∈ D, r q ≠ 0) (hrv : ∀ q ∈ D, partialV D r q ≠ 0)
    (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    let γ := Model2.renormLapse D Ω2 r
    let θ := bondiRadial D r φ
    let Θ := bondiRadial D r θ
    let ψ := partialU D φ
    partialU D Θ p =
      -(partialU D r p / (2 * r p) + Λ * γ p * r p) * Θ p +
        (-θ p * ((3 * Λ / 4) * γ p + (Λ / 2) * γ p * r p ^ 2 * θ p ^ 2 -
            partialU D r p / (2 * r p ^ 2)) +
          (partialU D r p * θ p + ψ p) / (4 * r p ^ 2) + ψ p / (2 * r p ^ 2)) := by
  intro γ θ Θ ψ
  have hs : IsDoubleNullSolution 2 Λ D Ω2 r φ :=
    ⟨by norm_num, hSol.2.1, hSol.2.2.1.of_le (by norm_num),
      hSol.2.2.2.1.of_le (by norm_num), hSol.2.2.2.2.1.of_le (by norm_num),
      hSol.2.2.2.2.2⟩
  have hU := hs.2.1 p hp
  have hrp := hr p hp
  have hrvp := hrv p hp
  have hθ : ContDiffOn ℝ 2 θ D := by
    exact (contDiffOn_partialV (n := 2) hSol.2.2.2.2.1 hs.2.1).div
      (contDiffOn_partialV (n := 2) (hSol.2.2.2.1.of_le (by norm_num)) hs.2.1) hrv
  let P := bondiFirstCoefficient Λ D Ω2 r
  have hdR := Cont180.dn_dr hs hp
  have hdψ := Cont180.dn_dφu hs hp
  have hdθ := hθ.differentiableOn (by norm_num) p hp
  have hdG : DifferentiableWithinAt ℝ γ D p :=
    Cont180.dwa_div (Cont180.dn_dΩ hs hp) (Cont180.dn_dA hs hp) hrvp
  have hdDen : DifferentiableWithinAt ℝ (fun q => 2 * r q) D p := hdR.const_mul 2
  have hdP : DifferentiableWithinAt ℝ P D p :=
    (Cont180.dwa_div (Cont180.dn_dB hs hp) hdDen (mul_ne_zero (by norm_num) hrp)).add
      ((hdG.const_mul (Λ / 2)).mul hdR)
  have hdψq : DifferentiableWithinAt ℝ (fun q => ψ q / (2 * r q)) D p :=
    Cont180.dwa_div hdψ hdDen (mul_ne_zero (by norm_num) hrp)
  have hdPt : DifferentiableWithinAt ℝ (fun q => P q * θ q) D p := hdP.mul hdθ
  have heq : EqOn (partialU D θ) (fun q => -1 * (P q * θ q) - ψ q / (2 * r q)) D := by
    intro q hq
    simpa only [θ, P, ψ, bondiFirstCoefficient, neg_mul, one_mul] using
      o2D2_firstRadialTransport hs hq (hr q hq) (hrv q hq)
  have hrad : bondiRadial D r (partialU D θ) p =
      -(bondiRadial D r P p) * θ p - P p * Θ p -
        bondiRadial D r ψ p / (2 * r p) + ψ p / (2 * r p ^ 2) := by
    change partialV D (partialU D θ) p / partialV D r p = _
    rw [partialV_congr heq hp,
      partialV_sub hU (hdPt.const_mul (-1)) hdψq,
      GT03.partialV_const_mul (-1) hU hdPt, partialV_mul hU hdP hdθ,
      Cont180.partialV_div' hU (mul_ne_zero (by norm_num) hrp) hdψ hdDen,
      GT03.partialV_const_mul 2 hU hdR]
    change _ = -(partialV D P p / partialV D r p) * θ p -
      P p * (partialV D θ p / partialV D r p) -
      (partialV D ψ p / partialV D r p) / (2 * r p) + ψ p / (2 * r p ^ 2)
    field_simp
    <;> ring
  have hcomm := o2D2_radialCommutator hs hθ hp hpi hrvp
  change partialU D Θ p = _ at hcomm
  rw [hcomm, hrad, o2D2_coefficientRadial hs hp hpi hrp hrvp,
    o2D2_radialIngoingScalar hs hp hpi hrp hrvp]
  dsimp only [P, bondiFirstCoefficient, γ, θ, Θ, ψ]
  field_simp
  <;> ring

/-- Graph node O2-D2 (RR-O2 §8.2): the coefficient P2 of the
second radial scalar transport. -/
noncomputable def bondiSecondCoefficient (Λ : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU D r p / (2 * r p) + Λ * Model2.renormLapse D Ω2 r p * r p

/-- Graph node O2-D2 (RR-O2 §8.2): the source S2 of the second
radial scalar transport, after substitution of the exact DP identity. -/
noncomputable def bondiSecondSource (Λ : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let γ := Model2.renormLapse D Ω2 r
  let θ := bondiRadial D r φ
  let ψ := partialU D φ;
  -θ p * ((3 * Λ / 4) * γ p + (Λ / 2) * γ p * r p ^ 2 * θ p ^ 2 -
    partialU D r p / (2 * r p ^ 2)) +
    (partialU D r p * θ p + ψ p) / (4 * r p ^ 2) + ψ p / (2 * r p ^ 2)

/-- Graph node O2-D2 (RR-O2 §8.2): subtract the two genuine
second radial transport equations in the same double-null chart. -/
theorem o2D2_differenceTransport
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 3 Λ D Ω2e re φe)
    (hr : ∀ q ∈ D, r q ≠ 0) (hrv : ∀ q ∈ D, partialV D r q ≠ 0)
    (hre : ∀ q ∈ D, re q ≠ 0) (hrve : ∀ q ∈ D, partialV D re q ≠ 0)
    (hp : p ∈ D) (hpi : p ∈ closure (interior D)) (ε : ℝ) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial D re (bondiRadial D re φe)
    let Ψ := fun q => Θe q - (1 - ε) * Θ q
    partialU D Ψ p =
      -bondiSecondCoefficient Λ D Ω2e re p * Ψ p +
        (bondiSecondSource Λ D Ω2e re φe p - (1 - ε) * bondiSecondSource Λ D Ω2 r φ p) -
        (1 - ε) * (bondiSecondCoefficient Λ D Ω2e re p -
          bondiSecondCoefficient Λ D Ω2 r p) * Θ p := by
  intro Θ Θe Ψ
  have hreg {Ω R F : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω R F)
      (hRv : ∀ q ∈ D, partialV D R q ≠ 0) :
      ContDiffOn ℝ 1 (bondiRadial D R (bondiRadial D R F)) D := by
    have h1 : ContDiffOn ℝ 2 (bondiRadial D R F) D :=
      (contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1).div
        (contDiffOn_partialV (n := 2) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1) hRv
    exact (contDiffOn_partialV (n := 1) h1 hs.2.1).div
      (contDiffOn_partialV (n := 1) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1) hRv
  have hd := (hreg hSol hrv).differentiableOn (by norm_num) p hp
  have hde := (hreg hSole hrve).differentiableOn (by norm_num) p hp
  dsimp only [Ψ]
  rw [partialU_sub (hSol.2.1 p hp) hde (hd.const_mul (1 - ε)),
    GT03.partialU_const_mul (1 - ε) (hSol.2.1 p hp) hd]
  rw [o2D2_secondRadialTransport hSole hre hrve hp hpi,
    o2D2_secondRadialTransport hSol hr hrv hp hpi]
  dsimp only [Θ, Θe, bondiSecondCoefficient, bondiSecondSource]
  ring

/-- Graph node O2-D2 (RR-O2 §8.2): the actual solution gives the
exact propagator at fixed v, and its value lies between zero and one.
Neither its defining ODE nor endpoint monotonicity is an extra hypothesis. -/
theorem o2D2_solutionPropagator
    {Λ a b v : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ) (hΛ : Λ < 0) (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D)
    (hr : ∀ t ∈ Icc a b, 0 < r (t, v))
    (hrv : ∀ t ∈ Icc a b, 0 < partialV D r (t, v))
    (hru : ∀ t ∈ Icc a b, partialU D r (t, v) ≤ 0) :
    Real.exp (∫ t in a..b, bondiSecondCoefficient Λ D Ω2 r (t, v)) =
      Real.sqrt (r (b, v) / r (a, v)) *
        (partialV D r (b, v) / partialV D r (a, v)) ^ 2 ∧
      Real.sqrt (r (b, v) / r (a, v)) *
        (partialV D r (b, v) / partialV D r (a, v)) ^ 2 ∈ Icc 0 1 := by
  have hmap : MapsTo (fun t => (t, v)) (Icc a b) D := hseg
  have hline : ContinuousOn (fun t : ℝ => (t, v)) (Icc a b) := by fun_prop
  have hreg : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hrvreg : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (n := 1) hreg hSol.2.1
  have hderiv {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => f (s, v)) (partialU D f (t, v)) (Icc a b) t := by
    have hl : HasDerivWithinAt (fun s : ℝ => (s, v)) ((1 : ℝ), (0 : ℝ)) (Icc a b) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)
    exact (hf.differentiableOn (by norm_num) _ (hseg t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hl hmap
  have hdrad (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => partialV D r (s, v))
        ((Λ / 2) * Model2.renormLapse D Ω2 r (t, v) * r (t, v) * partialV D r (t, v))
        (Icc a b) t := by
    have hw := (hSol.2.2.2.2.2.2 _ (hseg t ht)).2.1
    have heq : partialU D (partialV D r) (t, v) =
        (Λ / 2) * Model2.renormLapse D Ω2 r (t, v) * r (t, v) * partialV D r (t, v) := by
      unfold Model2.renormLapse
      field_simp [(hrv t ht).ne']
      nlinarith [hw]
    exact heq ▸ hderiv hrvreg t ht
  have hcR := hreg.continuousOn.comp hline hmap
  have hcRV := hrvreg.continuousOn.comp hline hmap
  have hcRU := (contDiffOn_partialU (n := 1) hreg hSol.2.1).continuousOn.comp hline hmap
  have hcG : ContinuousOn (fun t => Model2.renormLapse D Ω2 r (t, v)) (Icc a b) :=
    (hSol.2.2.1.continuousOn.comp hline hmap).div hcRV (fun t ht => (hrv t ht).ne')
  have hcP : ContinuousOn (fun t => partialU D r (t, v) / (2 * r (t, v)) +
      Λ * Model2.renormLapse D Ω2 r (t, v) * r (t, v)) (Icc a b) :=
    (hcRU.div (hcR.const_mul 2) (fun t ht => by exact mul_ne_zero (by norm_num) (hr t ht).ne')).add
      ((hcG.const_mul Λ).mul hcR)
  have heq := o2D2_propagator hab (hderiv (hreg.of_le (by norm_num))) hdrad hr hrv
    (hcP.intervalIntegrable_of_Icc (μ := volume) hab)
  have hmono := o2D2_segmentMonotonicity hSol hΛ hab hseg (fun t ht => (hr t ht).le) hru
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  exact ⟨heq, o2D2_propagator_le_one _ _ _ _ (hr a ha) (hr b hb).le hmono.1
    (hrv a ha) (hrv b hb).le hmono.2⟩

end CriticalCollapse.O2Chain
