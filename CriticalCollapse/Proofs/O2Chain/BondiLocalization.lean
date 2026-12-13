module

public import CriticalCollapse.Proofs.O2Chain.BondiDuhamel
public import CriticalCollapse.Proofs.Ria279.OpenRestrictionSix

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-D2 (RR-O2 section 8.2): localization by
an open set preserves both actual Bondi derivatives and both transport
coefficients. No radius positivity is needed for this exact restriction
identity, including at boundary points of the original domain. -/
theorem o2D2_bondiOpenRestriction {D O : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (Λ : ℝ)
    (hO : IsOpen O) (hp : p ∈ D ∩ O) :
    bondiRadial (D ∩ O) r φ p = bondiRadial D r φ p ∧
    bondiRadial (D ∩ O) r (bondiRadial (D ∩ O) r φ) p =
      bondiRadial D r (bondiRadial D r φ) p ∧
    bondiSecondCoefficient Λ (D ∩ O) Ω2 r p = bondiSecondCoefficient Λ D Ω2 r p ∧
    bondiSecondSource Λ (D ∩ O) Ω2 r φ p = bondiSecondSource Λ D Ω2 r φ p := by
  have hpart (f : ℝ × ℝ → ℝ) := Ria279.partials_inter_open6 (D := D) hO hp.2 f
  have hfirst (f : ℝ × ℝ → ℝ) :
      EqOn (bondiRadial (D ∩ O) r f) (bondiRadial D r f) (D ∩ O) := by
    intro q hq
    simp only [bondiRadial, (Ria279.partials_inter_open6 (D := D) hO hq.2 f).2,
      (Ria279.partials_inter_open6 (D := D) hO hq.2 r).2]
  refine ⟨hfirst φ hp, ?_, ?_, ?_⟩
  · change partialV (D ∩ O) (bondiRadial (D ∩ O) r φ) p /
      partialV (D ∩ O) r p = _
    rw [partialV_congr (hfirst φ) hp, (hpart (bondiRadial D r φ)).2, (hpart r).2]
    rfl
  · simp only [bondiSecondCoefficient, Model2.renormLapse, (hpart r).1, (hpart r).2]
  · simp only [bondiSecondSource, Model2.renormLapse, hfirst φ hp,
      (hpart r).1, (hpart r).2, (hpart φ).1]

/-- Graph node O2-D2 (RR-O2 section 8.2): the actual second Bondi
transport requires nonzero radius and outgoing radius derivative only
in an open neighborhood of the evaluation point within D. The conclusion
retains every derivative on D, so a centre elsewhere in D is permitted. -/
theorem o2D2_secondTransport_local {Λ : ℝ} {D O : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hO : IsOpen O) (hp : p ∈ D ∩ O) (hpi : p ∈ closure (interior D))
    (hr : ∀ q ∈ D ∩ O, r q ≠ 0)
    (hrv : ∀ q ∈ D ∩ O, partialV D r q ≠ 0) :
    partialU D (bondiRadial D r (bondiRadial D r φ)) p =
      -bondiSecondCoefficient Λ D Ω2 r p * bondiRadial D r (bondiRadial D r φ) p +
        bondiSecondSource Λ D Ω2 r φ p := by
  let E := D ∩ O
  have hE : UniqueDiffOn ℝ E := hSol.2.1.inter hO
  have hs := Model2.isDoubleNullSolution_mono hSol (show E ⊆ D from inter_subset_left) hE
  have hrvE : ∀ q ∈ E, partialV E r q ≠ 0 := by
    intro q hq
    rw [(Ria279.partials_inter_open6 (D := D) hO hq.2 r).2]
    exact hrv q hq
  have hpiE : p ∈ closure (interior E) := by
    rw [interior_inter, hO.interior_eq]
    exact hO.closure_inter ⟨hpi, hp.2⟩
  have heq : EqOn (bondiRadial E r (bondiRadial E r φ))
      (bondiRadial D r (bondiRadial D r φ)) E :=
    fun q hq => (o2D2_bondiOpenRestriction (Ω2 := Ω2) (r := r) (φ := φ) Λ hO hq).2.1
  have hlocal := o2D2_secondRadialTransport hs hr hrvE hp hpiE
  change partialU E (bondiRadial E r (bondiRadial E r φ)) p =
    -bondiSecondCoefficient Λ E Ω2 r p * bondiRadial E r (bondiRadial E r φ) p +
      bondiSecondSource Λ E Ω2 r φ p at hlocal
  rw [partialU_congr heq hp,
    (Ria279.partials_inter_open6 (D := D) hO hp.2 _).1,
    heq hp, (o2D2_bondiOpenRestriction (Ω2 := Ω2) (r := r) (φ := φ) Λ hO hp).2.2.1,
    (o2D2_bondiOpenRestriction (Ω2 := Ω2) (r := r) (φ := φ) Λ hO hp).2.2.2] at hlocal
  exact hlocal

/-- Graph node O2-D2 (RR-O2 section 8.2): regularity of the actual
Bondi scalar and transport coefficients on a relatively open patch.
The functions in the conclusion still use the original derivative domain. -/
theorem o2D2_transportRegularity_local {Λ : ℝ} {D O : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hO : IsOpen O) (hr : ∀ q ∈ D ∩ O, r q ≠ 0)
    (hrv : ∀ q ∈ D ∩ O, partialV D r q ≠ 0) :
    ContDiffOn ℝ 1 (bondiRadial D r (bondiRadial D r φ)) (D ∩ O) ∧
    ContinuousOn (bondiSecondCoefficient Λ D Ω2 r) (D ∩ O) ∧
    ContinuousOn (bondiSecondSource Λ D Ω2 r φ) (D ∩ O) := by
  have hs := Model2.isDoubleNullSolution_mono hSol inter_subset_left (hSol.2.1.inter hO)
  have hrvE : ∀ q ∈ D ∩ O, partialV (D ∩ O) r q ≠ 0 := by
    intro q hq
    rw [(Ria279.partials_inter_open6 (D := D) hO hq.2 r).2]
    exact hrv q hq
  have hc := o2D2_transportContinuous hs hr hrvE
  refine ⟨(o2D2_secondRadialRegularity hs hrvE).congr (fun q hq => ?_),
    hc.1.congr (fun q hq => ?_), hc.2.congr (fun q hq => ?_)⟩
  · exact (o2D2_bondiOpenRestriction (Ω2 := Ω2) Λ hO hq).2.1.symm
  · exact (o2D2_bondiOpenRestriction (φ := φ) Λ hO hq).2.2.1.symm
  · exact (o2D2_bondiOpenRestriction Λ hO hq).2.2.2.symm

/-- Graph node O2-D2 (RR-O2 section 8.2): exact Duhamel on an
ingoing segment for two actual solutions, with positivity required only
on open patches around that segment. The original domains may contain
their centres. Every quantity in the conclusion uses its original fixed
domain, including both second Bondi derivatives and the source integral. -/
theorem o2D2_solutionDuhamel_local
    {Λ a b v : ℝ} {D De O Oe : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ω2e re φe)
    (hO : IsOpen O) (hOe : IsOpen Oe)
    (hr : ∀ q ∈ D ∩ O, 0 < r q) (hrv : ∀ q ∈ D ∩ O, 0 < partialV D r q)
    (hre : ∀ q ∈ De ∩ Oe, 0 < re q) (hrve : ∀ q ∈ De ∩ Oe, 0 < partialV De re q)
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∩ O)
    (hinterior : ∀ t ∈ Icc a b, (t, v) ∈ closure (interior D))
    (hsege : ∀ t ∈ Icc a b, (t, v) ∈ De ∩ Oe)
    (hinteriore : ∀ t ∈ Icc a b, (t, v) ∈ closure (interior De)) (ε : ℝ) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun q => Θe q - (1 - ε) * Θ q
    let source := fun q =>
      (bondiSecondSource Λ De Ω2e re φe q - (1 - ε) * bondiSecondSource Λ D Ω2 r φ q) -
        (1 - ε) * (bondiSecondCoefficient Λ De Ω2e re q -
          bondiSecondCoefficient Λ D Ω2 r q) * Θ q
    Ψ (a, v) =
      (Real.sqrt (re (b, v) / re (a, v)) *
        (partialV De re (b, v) / partialV De re (a, v)) ^ 2) * Ψ (b, v) -
      ∫ t in a..b, (Real.sqrt (re (t, v) / re (a, v)) *
        (partialV De re (t, v) / partialV De re (a, v)) ^ 2) * source (t, v) := by
  intro Θ Θe Ψ source
  have hr0 := fun q hq => (hr q hq).ne'
  have hrv0 := fun q hq => (hrv q hq).ne'
  have hre0 := fun q hq => (hre q hq).ne'
  have hrve0 := fun q hq => (hrve q hq).ne'
  have hreg := o2D2_transportRegularity_local hSol hO hr0 hrv0
  have hrege := o2D2_transportRegularity_local hSole hOe hre0 hrve0
  have hline : ContinuousOn (fun t : ℝ => (t, v)) (Icc a b) := by fun_prop
  have hsource : ContinuousOn (fun t => source (t, v)) (Icc a b) :=
    ((hrege.2.2.comp hline hsege).sub ((hreg.2.2.comp hline hseg).const_mul (1 - ε))).sub
      ((((hrege.2.1.comp hline hsege).sub (hreg.2.1.comp hline hseg)).const_mul (1 - ε)).mul
        (hreg.1.continuousOn.comp hline hseg))
  have hderiv {S A : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hA : IsOpen A) (hf : ContDiffOn ℝ 1 f (S ∩ A))
      (hlineS : ∀ t ∈ Icc a b, (t, v) ∈ S ∩ A) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => f (s, v)) (partialU S f (t, v)) (Icc a b) t := by
    have hl : HasDerivWithinAt (fun s : ℝ => (s, v)) ((1 : ℝ), (0 : ℝ)) (Icc a b) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)
    have hh := (hf.differentiableOn (by norm_num) _ (hlineS t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hl hlineS
    change HasDerivWithinAt (fun s => f (s, v)) (partialU (S ∩ A) f (t, v)) (Icc a b) t at hh
    rwa [(Ria279.partials_inter_open6 (D := S) hA (hlineS t ht).2 f).1] at hh
  have hΨderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => Ψ (s, v))
        (-bondiSecondCoefficient Λ De Ω2e re (t, v) * Ψ (t, v) + source (t, v))
        (Icc a b) t := by
    have hd := (hderiv hOe hrege.1 hsege t ht).sub
      ((hderiv hO hreg.1 hseg t ht).const_mul (1 - ε))
    rw [o2D2_secondTransport_local hSole hOe (hsege t ht) (hinteriore t ht) hre0 hrve0,
      o2D2_secondTransport_local hSol hO (hseg t ht) (hinterior t ht) hr0 hrv0] at hd
    convert hd using 1 <;> dsimp [source, Ψ, Θ, Θe] <;> ring
  let H := fun t => Real.log (re (t, v)) / 2 + 2 * Real.log (partialV De re (t, v))
  have hRreg : ContDiffOn ℝ 2 re De := hSole.2.2.2.1.of_le (by norm_num)
  have hRVreg : ContDiffOn ℝ 1 (partialV De re) De := contDiffOn_partialV hRreg hSole.2.1
  have hRVderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => partialV De re (s, v))
        ((Λ / 2) * Model2.renormLapse De Ω2e re (t, v) * re (t, v) * partialV De re (t, v))
        (Icc a b) t := by
    have hw := (hSole.2.2.2.2.2.2 _ (hsege t ht).1).2.1
    have heq : partialU De (partialV De re) (t, v) =
        (Λ / 2) * Model2.renormLapse De Ω2e re (t, v) * re (t, v) * partialV De re (t, v) := by
      unfold Model2.renormLapse
      field_simp [(hrve _ (hsege t ht)).ne']
      nlinarith only [hw]
    exact heq ▸ hderiv hOe (hRVreg.mono inter_subset_left) hsege t ht
  have hH (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt H (bondiSecondCoefficient Λ De Ω2e re (t, v)) (Icc a b) t :=
    o2D2_logPrimitive (hderiv hOe ((hRreg.of_le (by norm_num)).mono inter_subset_left) hsege t ht)
      (hRVderiv t ht) (hre _ (hsege t ht)) (hrve _ (hsege t ht))
  have hduhamel := o2D2_duhamel hab hΨderiv hH hsource
  have hkernel (t : ℝ) (ht : t ∈ Icc a b) :
      Real.exp (H t - H a) = Real.sqrt (re (t, v) / re (a, v)) *
        (partialV De re (t, v) / partialV De re (a, v)) ^ 2 :=
    o2D2_expLogKernel _ _ _ _ (hre _ (hsege a ⟨le_rfl, hab⟩)) (hre _ (hsege t ht))
      (hrve _ (hsege a ⟨le_rfl, hab⟩)) (hrve _ (hsege t ht))
  rw [hkernel b ⟨hab, le_rfl⟩] at hduhamel
  rw [hduhamel]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  dsimp only
  rw [hkernel t ht]

/-- Graph node O2-D2 (RR-O2 sections 8.2--8.3): the actual terminal
inequality and the exact propagator bound on local positive patches.
Radius positivity on the entire original solution domain is unnecessary.
Quantitative source estimates are deliberately not assumed as graph inputs. -/
theorem o2D2_terminalEstimate_local
    {Λ a b v : ℝ} {D De O Oe : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 3 Λ De Ω2e re φe)
    (hO : IsOpen O) (hOe : IsOpen Oe)
    (hr : ∀ q ∈ D ∩ O, 0 < r q) (hrv : ∀ q ∈ D ∩ O, 0 < partialV D r q)
    (hre : ∀ q ∈ De ∩ Oe, 0 < re q) (hrve : ∀ q ∈ De ∩ Oe, 0 < partialV De re q)
    (hΛ : Λ < 0) (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D ∩ O)
    (hinterior : ∀ t ∈ Icc a b, (t, v) ∈ closure (interior D))
    (hsege : ∀ t ∈ Icc a b, (t, v) ∈ De ∩ Oe)
    (hinteriore : ∀ t ∈ Icc a b, (t, v) ∈ closure (interior De))
    (hru : ∀ t ∈ Icc a b, partialU De re (t, v) ≤ 0) (ε : ℝ) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial De re (bondiRadial De re φe)
    let Ψ := fun q => Θe q - (1 - ε) * Θ q
    let source := fun q =>
      (bondiSecondSource Λ De Ω2e re φe q - (1 - ε) * bondiSecondSource Λ D Ω2 r φ q) -
        (1 - ε) * (bondiSecondCoefficient Λ De Ω2e re q -
          bondiSecondCoefficient Λ D Ω2 r q) * Θ q
    let K := fun t => Real.sqrt (re (t, v) / re (a, v)) *
      (partialV De re (t, v) / partialV De re (a, v)) ^ 2
    (∀ t ∈ Icc a b, K t ∈ Icc 0 1) ∧
      |Ψ (a, v)| ≤ K b * |Ψ (b, v)| + ∫ t in a..b, K t * |source (t, v)| := by
  intro Θ Θe Ψ source K
  have hs2 : IsDoubleNullSolution 2 Λ De Ω2e re φe :=
    ⟨by norm_num, hSole.2.1, hSole.2.2.1.of_le (by norm_num),
      hSole.2.2.2.1.of_le (by norm_num), hSole.2.2.2.2.1.of_le (by norm_num),
      hSole.2.2.2.2.2⟩
  have hkernel (t : ℝ) (ht : t ∈ Icc a b) : K t ∈ Icc 0 1 := by
    have hsub (s : ℝ) (hs : s ∈ Icc a t) : s ∈ Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    exact (o2D2_solutionPropagator hs2 hΛ ht.1
      (fun s hs => (hsege s (hsub s hs)).1)
      (fun s hs => hre _ (hsege s (hsub s hs)))
      (fun s hs => hrve _ (hsege s (hsub s hs)))
      (fun s hs => hru s (hsub s hs))).2
  refine ⟨hkernel, ?_⟩
  have hd := o2D2_solutionDuhamel_local hSol hSole hO hOe hr hrv hre hrve hab
    hseg hinterior hsege hinteriore ε
  change Ψ (a, v) = K b * Ψ (b, v) - ∫ t in a..b, K t * source (t, v) at hd
  have hKb : 0 ≤ K b := (hkernel b ⟨hab, le_rfl⟩).1
  have hint : (∫ t in a..b, |K t * source (t, v)|) =
      ∫ t in a..b, K t * |source (t, v)| := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [abs_mul, abs_of_nonneg (hkernel t ht).1]
  rw [hd]
  calc
    _ ≤ |K b * Ψ (b, v)| + |∫ t in a..b, K t * source (t, v)| := abs_sub _ _
    _ ≤ K b * |Ψ (b, v)| + ∫ t in a..b, |K t * source (t, v)| := by
      rw [abs_mul, abs_of_nonneg hKb]
      exact add_le_add le_rfl (intervalIntegral.abs_integral_le_integral_abs hab)
    _ = _ := by rw [hint]

end CriticalCollapse.O2Chain
