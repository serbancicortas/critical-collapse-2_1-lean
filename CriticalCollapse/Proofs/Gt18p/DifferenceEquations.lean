module

public import CriticalCollapse.Proofs.DoubleNull.GT02
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/--: the difference convention is first minus second. -/
def delta (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f₁ p - f₂ p

/--: the source in the equation for the scalar difference,
using the frozen within-domain partials. -/
noncomputable def scalarSource (D : Set (ℝ × ℝ)) (r₁ r₂ φ₂ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  -(2 * delta r₁ r₂ p * partialU D (partialV D φ₂) p +
    partialU D (delta r₁ r₂) p * partialV D φ₂ p +
    partialV D (delta r₁ r₂) p * partialU D φ₂ p)

/-- Graph node GT-18p#flux-identity-and-source:
the mixed derivative of a difference is the difference of the mixed derivatives. -/
theorem gt18p_mixed_delta {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (delta f g)) p =
      partialU D (partialV D f) p - partialU D (partialV D g) p := by
  have he : EqOn (partialV D (delta f g))
      (fun q => partialV D f q - partialV D g q) D := by
    intro q hq
    exact partialV_sub (hD q hq)
      (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  rw [partialU_congr he hp]
  exact partialU_sub (hD p hp) (differentiableWithinAt_partialV hf hD hp)
    (differentiableWithinAt_partialV hg hD hp)

/-- Graph node GT-18p#flux-identity-and-source:
subtracting the two frozen scalar wave equations gives `L_{r₁} δφ = S₁`.
This holds on the boundary as well as in the interior. -/
theorem gt18p_scalar_difference {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ D Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ D Ω₂ r₂ φ₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    degWaveOp D r₁ (delta φ₁ φ₂) p = scalarSource D r₁ r₂ φ₂ p := by
  have w₁ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₁
  have w₂ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₂
  have e₁ := (w₁.wave p hp).1
  have e₂ := (w₂.wave p hp).1
  have hr₁ := w₁.contDiffOn_r.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hr₂ := w₂.contDiffOn_r.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  unfold degWaveOp scalarSource
  rw [gt18p_mixed_delta w₁.uniqueDiffOn w₁.contDiffOn_φ w₂.contDiffOn_φ hp]
  rw [show delta φ₁ φ₂ = (fun q => φ₁ q - φ₂ q) from rfl,
    show delta r₁ r₂ = (fun q => r₁ q - r₂ q) from rfl]
  rw [partialU_sub (w₁.uniqueDiffOn p hp)
      (w₁.contDiffOn_φ.differentiableOn (by norm_num) p hp)
      (w₂.contDiffOn_φ.differentiableOn (by norm_num) p hp),
    partialV_sub (w₁.uniqueDiffOn p hp)
      (w₁.contDiffOn_φ.differentiableOn (by norm_num) p hp)
      (w₂.contDiffOn_φ.differentiableOn (by norm_num) p hp),
    partialU_sub (w₁.uniqueDiffOn p hp)
      (hr₁.differentiableOn (by norm_num) p hp)
      (hr₂.differentiableOn (by norm_num) p hp),
    partialV_sub (w₁.uniqueDiffOn p hp)
      (hr₁.differentiableOn (by norm_num) p hp)
      (hr₂.differentiableOn (by norm_num) p hp)]
  dsimp only
  nlinarith [e₁, e₂]

/-- Graph node GT-18p#flux-identity-and-source:
the pointwise divergence identity whose integral is the requested weighted flux. -/
theorem gt18p_energy_divergence {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ D Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ D Ω₂ r₂ φ₂) {p : ℝ × ℝ}
    (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialU D (fun q => r₁ q * partialV D (delta φ₁ φ₂) q ^ 2) p +
      partialV D (fun q => r₁ q * partialU D (delta φ₁ φ₂) q ^ 2) p =
    -partialT D r₁ p * partialU D (delta φ₁ φ₂) p * partialV D (delta φ₁ φ₂) p +
      (partialU D (delta φ₁ φ₂) p + partialV D (delta φ₁ φ₂) p) *
        scalarSource D r₁ r₂ φ₂ p := by
  have w₁ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₁
  have w₂ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₂
  have hr := w₁.contDiffOn_r.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hφ : ContDiffOn ℝ 2 (delta φ₁ φ₂) D := w₁.contDiffOn_φ.sub w₂.contDiffOn_φ
  rw [nullEnergy_u w₁.uniqueDiffOn hp hr hφ,
    nullEnergy_v w₁.uniqueDiffOn hp hpi hr hφ, gt18p_scalar_difference h₁ h₂ hp]
  unfold partialT
  ring

/-- Graph node GT-18p#flux-identity-and-source:
the source separates the time derivative of the radius difference and the scalar parity defect. -/
theorem gt18p_source_decomposition (D : Set (ℝ × ℝ))
    (r₁ r₂ φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    scalarSource D r₁ r₂ φ₂ p =
      -2 * delta r₁ r₂ p * partialU D (partialV D φ₂) p -
      partialT D (delta r₁ r₂) p * partialV D φ₂ p -
      partialV D (delta r₁ r₂) p * (partialU D φ₂ p - partialV D φ₂ p) := by
  unfold scalarSource partialT
  ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
the exact mixed radius difference equation, before integration from the cone. -/
theorem gt18p_radius_difference {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ D Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ D Ω₂ r₂ φ₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (delta r₁ r₂)) p =
      (Λ / 2) * (Ω₁ p * delta r₁ r₂ p + r₂ p * delta Ω₁ Ω₂ p) := by
  have w₁ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₁
  have w₂ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₂
  have e₁ := (w₁.wave p hp).2.1
  have e₂ := (w₂.wave p hp).2.1
  rw [gt18p_mixed_delta w₁.uniqueDiffOn (w₁.contDiffOn_r.of_le (by norm_num))
    (w₂.contDiffOn_r.of_le (by norm_num)) hp]
  unfold delta
  nlinarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
the exact mixed log-lapse difference equation contains just the two scalar first differences. -/
theorem gt18p_lapse_difference {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ D Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ D Ω₂ r₂ φ₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (delta (fun q => Real.log (Ω₁ q))
      (fun q => Real.log (Ω₂ q)))) p =
    -partialU D (delta φ₁ φ₂) p * partialV D φ₁ p -
      partialU D φ₂ p * partialV D (delta φ₁ φ₂) p + (Λ / 2) * delta Ω₁ Ω₂ p := by
  have w₁ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₁
  have w₂ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₂
  have hω₁ : ContDiffOn ℝ 2 (fun q => Real.log (Ω₁ q)) D :=
    w₁.contDiffOn_Ω2.log (fun q hq => (w₁.Ω2_pos q hq).ne')
  have hω₂ : ContDiffOn ℝ 2 (fun q => Real.log (Ω₂ q)) D :=
    w₂.contDiffOn_Ω2.log (fun q hq => (w₂.Ω2_pos q hq).ne')
  have e₁ := (w₁.wave p hp).2.2
  have e₂ := (w₂.wave p hp).2.2
  rw [gt18p_mixed_delta w₁.uniqueDiffOn hω₁ hω₂ hp]
  rw [show delta φ₁ φ₂ = (fun q => φ₁ q - φ₂ q) from rfl,
    partialU_sub (w₁.uniqueDiffOn p hp)
      (w₁.contDiffOn_φ.differentiableOn (by norm_num) p hp)
      (w₂.contDiffOn_φ.differentiableOn (by norm_num) p hp),
    partialV_sub (w₁.uniqueDiffOn p hp)
      (w₁.contDiffOn_φ.differentiableOn (by norm_num) p hp)
      (w₂.contDiffOn_φ.differentiableOn (by norm_num) p hp)]
  unfold delta
  nlinarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
the outgoing Raychaudhuri difference uses only the outgoing log-lapse difference. -/
theorem gt18p_ray_difference {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ D Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ D Ω₂ r₂ φ₂) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (delta r₁ r₂)) p =
      partialV D (fun q => Real.log (Ω₁ q)) p * partialV D (delta r₁ r₂) p +
      partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) p *
        partialV D r₂ p - delta r₁ r₂ p * partialV D φ₁ p ^ 2 -
      r₂ p * (partialV D φ₁ p + partialV D φ₂ p) * partialV D (delta φ₁ φ₂) p := by
  have w₁ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₁
  have w₂ := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution h₂
  have hr₁ : ContDiffOn ℝ 2 r₁ D := w₁.contDiffOn_r.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := w₂.contDiffOn_r.of_le (by norm_num)
  have hω₁ := w₁.contDiffOn_Ω2.log (fun q hq => (w₁.Ω2_pos q hq).ne')
  have hω₂ := w₂.contDiffOn_Ω2.log (fun q hq => (w₂.Ω2_pos q hq).ne')
  have e₁ := (BPIds2.gt04_constraints_of_ray w₁.uniqueDiffOn hr₁
    (w₁.contDiffOn_Ω2.of_le (by norm_num)) hp (w₁.Ω2_pos p hp)
      (h₁.2.2.2.2.2.2 p hp).2.2.2.1 (h₁.2.2.2.2.2.2 p hp).2.2.2.2).2
  have e₂ := (BPIds2.gt04_constraints_of_ray w₂.uniqueDiffOn hr₂
    (w₂.contDiffOn_Ω2.of_le (by norm_num)) hp (w₂.Ω2_pos p hp)
      (h₂.2.2.2.2.2.2 p hp).2.2.2.1 (h₂.2.2.2.2.2.2 p hp).2.2.2.2).2
  have he : EqOn (partialV D (delta r₁ r₂))
      (fun q => partialV D r₁ q - partialV D r₂ q) D := by
    intro q hq
    exact partialV_sub (w₁.uniqueDiffOn q hq)
      (hr₁.differentiableOn (by norm_num) q hq)
      (hr₂.differentiableOn (by norm_num) q hq)
  rw [partialV_congr he hp, partialV_sub (w₁.uniqueDiffOn p hp)
    (differentiableWithinAt_partialV hr₁ w₁.uniqueDiffOn hp)
    (differentiableWithinAt_partialV hr₂ w₁.uniqueDiffOn hp)]
  rw [he hp]
  rw [show delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)) =
      (fun q => Real.log (Ω₁ q) - Real.log (Ω₂ q)) from rfl,
    partialV_sub (w₁.uniqueDiffOn p hp)
      (hω₁.differentiableOn (by norm_num) p hp) (hω₂.differentiableOn (by norm_num) p hp),
    show delta φ₁ φ₂ = (fun q => φ₁ q - φ₂ q) from rfl,
    partialV_sub (w₁.uniqueDiffOn p hp)
      (w₁.contDiffOn_φ.differentiableOn (by norm_num) p hp)
      (w₂.contDiffOn_φ.differentiableOn (by norm_num) p hp)]
  unfold GT03.constraintV at e₁ e₂
  unfold delta
  nlinarith

/-- Graph node GT-18p#flux-identity-and-source:
an unconditional pointwise source bound before uniform coefficient bounds are chosen. -/
theorem gt18p_source_abs (D : Set (ℝ × ℝ)) (r₁ r₂ φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    |scalarSource D r₁ r₂ φ₂ p| ≤
      2 * |delta r₁ r₂ p| * |partialU D (partialV D φ₂) p| +
      |partialT D (delta r₁ r₂) p| * |partialV D φ₂ p| +
      |partialV D (delta r₁ r₂) p| * |partialU D φ₂ p - partialV D φ₂ p| := by
  rw [gt18p_source_decomposition]
  calc
    _ ≤ |-2 * delta r₁ r₂ p * partialU D (partialV D φ₂) p -
        partialT D (delta r₁ r₂) p * partialV D φ₂ p| +
        |partialV D (delta r₁ r₂) p * (partialU D φ₂ p - partialV D φ₂ p)| := abs_sub _ _
    _ ≤ (|-2 * delta r₁ r₂ p * partialU D (partialV D φ₂) p| +
        |partialT D (delta r₁ r₂) p * partialV D φ₂ p|) +
        |partialV D (delta r₁ r₂) p * (partialU D φ₂ p - partialV D φ₂ p)| :=
      add_le_add (abs_sub _ _) le_rfl
    _ = _ := by simp only [abs_mul, abs_neg]; norm_num

/-- Graph node GT-18p#flux-identity-and-source:
the radius weight makes both centre flux densities zero. -/
theorem gt18p_centre_flux_zero (D : Set (ℝ × ℝ)) (r ψ : ℝ × ℝ → ℝ)
    {t : ℝ} (hr : r (t, t) = 0) :
    r (t, t) * partialU D ψ (t, t) ^ 2 = 0 ∧
      r (t, t) * partialV D ψ (t, t) ^ 2 = 0 := by
  simp [hr]

/-- Graph node GT-18p#delta-geometry-log-estimates:
the horizontal slice chain rule.
It retains the derivative within the original two-dimensional domain. -/
theorem hasDerivWithinAt_sliceU {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableWithinAt ℝ f D (u, v))
    (hm : MapsTo (fun x => (x, v)) I D) :
    HasDerivWithinAt (fun x => f (x, v)) (partialU D f (u, v)) I u := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt u
    ((hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I v)) hm

/-- Graph node GT-18p#delta-geometry-log-estimates:
the vertical slice chain rule.
It retains the derivative within the original two-dimensional domain. -/
theorem hasDerivWithinAt_sliceV {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {u v : ℝ}
    (hf : DifferentiableWithinAt ℝ f D (u, v))
    (hm : MapsTo (fun x => (u, x)) I D) :
    HasDerivWithinAt (fun x => f (u, x)) (partialV D f (u, v)) I v := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt v
    ((hasDerivWithinAt_const v I u).prodMk (hasDerivWithinAt_id v I)) hm

/-- Graph node GT-18p#delta-geometry-log-estimates:
the fundamental theorem on an incoming segment for the frozen partial. -/
theorem integral_partialU {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a b v : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hm : MapsTo (fun x => (x, v)) (Icc a b) D) :
    (∫ x in a..b, partialU D f (x, v)) = f (b, v) - f (a, v) := by
  have hc : ContinuousOn (fun x => f (x, v)) (Icc a b) :=
    hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm
  have hd : ContinuousOn (fun x => partialU D f (x, v)) (Icc a b) :=
    (contDiffOn_partialU (n := 0) (hf.of_le (by norm_num)) hD).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
  · intro x hx
    exact (hasDerivWithinAt_sliceU (hf.differentiableOn one_ne_zero _ (hm ⟨hx.1.le, hx.2.le⟩))
      hm).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · exact hd.intervalIntegrable_of_Icc hab

/-- Graph node GT-18p#delta-geometry-log-estimates:
the fundamental theorem on an outgoing segment for the frozen partial. -/
theorem integral_partialV {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a b u : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hm : MapsTo (fun x => (u, x)) (Icc a b) D) :
    (∫ x in a..b, partialV D f (u, x)) = f (u, b) - f (u, a) := by
  have hc : ContinuousOn (fun x => f (u, x)) (Icc a b) :=
    hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hd : ContinuousOn (fun x => partialV D f (u, x)) (Icc a b) :=
    (contDiffOn_partialV (n := 0) (hf.of_le (by norm_num)) hD).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
  · intro x hx
    exact (hasDerivWithinAt_sliceV (hf.differentiableOn one_ne_zero _ (hm ⟨hx.1.le, hx.2.le⟩))
      hm).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · exact hd.intervalIntegrable_of_Icc hab

/-- Graph node GT-18p#flux-identity-and-source:
equal cone traces force the outgoing scalar difference derivative to vanish,
including the cone endpoints. -/
theorem gt18p_cone_derivative_zero {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {d v : ℝ} (hd : 0 < d) (hv : v ∈ Icc 0 d)
    (hf : ContDiffOn ℝ 1 f D) (hg : ContDiffOn ℝ 1 g D)
    (hm : MapsTo (fun x => ((0 : ℝ), x)) (Icc 0 d) D)
    (he : ∀ x ∈ Icc 0 d, f (0, x) = g (0, x)) :
    partialV D (delta f g) (0, v) = 0 := by
  have hdf : ContDiffOn ℝ 1 (delta f g) D := hf.sub hg
  have hder := hasDerivWithinAt_sliceV
    (hdf.differentiableOn one_ne_zero _ (hm hv)) hm
  have hz : HasDerivWithinAt (fun x => delta f g (0, x)) 0 (Icc 0 d) v := by
    apply (hasDerivWithinAt_const v (Icc 0 d) (0 : ℝ)).congr
    · intro x hx
      exact sub_eq_zero.mpr (he x hx)
    · exact sub_eq_zero.mpr (he v hv)
  exact (hder.derivWithin (uniqueDiffOn_Icc hd v hv)).symm.trans
    (hz.derivWithin (uniqueDiffOn_Icc hd v hv))

/-- Graph node GT-18p#delta-geometry-log-estimates:
the outgoing radius difference is the incoming integral of the mixed radius equation.
Equal cone radius data supply its zero initial value. -/
theorem gt18p_radius_integral {Λ d u v : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (he : ∀ x ∈ Icc 0 d, r₁ (0, x) = r₂ (0, x))
    (hp : (u, v) ∈ CentreExt.centreTriangle 0 d) :
    partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (u, v) =
      ∫ x in 0..u, (Λ / 2) * (Ω₁ (x, v) * delta r₁ r₂ (x, v) +
        r₂ (x, v) * delta Ω₁ Ω₂ (x, v)) := by
  let D := CentreExt.centreTriangle 0 d
  have hD := h₁.2.1
  have hr₁ : ContDiffOn ℝ 2 r₁ D := h₁.2.2.2.1.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := h₂.2.2.2.1.of_le (by norm_num)
  have hm : MapsTo (fun x => (x, v)) (Icc 0 u) D := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hp.2.1, hp.2.2⟩
  have hm₀ : MapsTo (fun x => ((0 : ℝ), x)) (Icc 0 d) D := by
    intro x hx
    exact ⟨le_rfl, hx.1, hx.2⟩
  have hz := gt18p_cone_derivative_zero hd ⟨hp.1.trans hp.2.1, hp.2.2⟩
    (hr₁.of_le (by norm_num)) (hr₂.of_le (by norm_num)) hm₀ he
  have hi := integral_partialU hp.1 hD (contDiffOn_partialV (n := 1) (hr₁.sub hr₂) hD) hm
  change (∫ x in 0..u, partialU D (partialV D (delta r₁ r₂)) (x, v)) =
    partialV D (delta r₁ r₂) (u, v) - partialV D (delta r₁ r₂) (0, v) at hi
  rw [hz, sub_zero] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hp.1] at hx
  exact gt18p_radius_difference h₁ h₂ (hm hx)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the outgoing log-lapse difference has the source's exact incoming integral formula.
The zero cone term follows from equality of the lapse traces. -/
theorem gt18p_lapse_integral {Λ d u v : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (he : ∀ x ∈ Icc 0 d, Ω₁ (0, x) = Ω₂ (0, x))
    (hp : (u, v) ∈ CentreExt.centreTriangle 0 d) :
    partialV (CentreExt.centreTriangle 0 d)
      (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) =
      ∫ x in 0..u,
        -partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, v) *
          partialV (CentreExt.centreTriangle 0 d) φ₁ (x, v) -
        partialU (CentreExt.centreTriangle 0 d) φ₂ (x, v) *
          partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, v) +
        (Λ / 2) * delta Ω₁ Ω₂ (x, v) := by
  let D := CentreExt.centreTriangle 0 d
  have hD := h₁.2.1
  have hω₁ : ContDiffOn ℝ 2 (fun q => Real.log (Ω₁ q)) D :=
    h₁.2.2.1.log (fun q hq => (h₁.2.2.2.2.2.1 q hq).ne')
  have hω₂ : ContDiffOn ℝ 2 (fun q => Real.log (Ω₂ q)) D :=
    h₂.2.2.1.log (fun q hq => (h₂.2.2.2.2.2.1 q hq).ne')
  have hm : MapsTo (fun x => (x, v)) (Icc 0 u) D := by
    intro x hx
    exact ⟨hx.1, hx.2.trans hp.2.1, hp.2.2⟩
  have hm₀ : MapsTo (fun x => ((0 : ℝ), x)) (Icc 0 d) D := by
    intro x hx
    exact ⟨le_rfl, hx.1, hx.2⟩
  have hz := gt18p_cone_derivative_zero hd ⟨hp.1.trans hp.2.1, hp.2.2⟩
    (hω₁.of_le (by norm_num)) (hω₂.of_le (by norm_num)) hm₀
      (fun x hx => congrArg Real.log (he x hx))
  have hi := integral_partialU hp.1 hD (contDiffOn_partialV (n := 1) (hω₁.sub hω₂) hD) hm
  change (∫ x in 0..u, partialU D (partialV D
    (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)))) (x, v)) =
    partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) -
    partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (0, v) at hi
  rw [hz, sub_zero] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hp.1] at hx
  exact gt18p_lapse_difference h₁ h₂ (hm hx)

/-- Graph node GT-18p#delta-geometry-log-estimates:
outgoing reconstruction from the diagonal for any `C¹` difference. -/
theorem gt18p_diagonal_reconstruction {d u v : ℝ} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (CentreExt.centreTriangle 0 d))
    (hf : ContDiffOn ℝ 1 f (CentreExt.centreTriangle 0 d))
    (hg : ContDiffOn ℝ 1 g (CentreExt.centreTriangle 0 d))
    (hp : (u, v) ∈ CentreExt.centreTriangle 0 d) :
    delta f g (u, v) = delta f g (u, u) +
      ∫ x in u..v, partialV (CentreExt.centreTriangle 0 d) (delta f g) (u, x) := by
  have hm : MapsTo (fun x => (u, x)) (Icc u v) (CentreExt.centreTriangle 0 d) := by
    intro x hx
    exact ⟨hp.1, hx.1, hx.2.trans hp.2.2⟩
  have hi := integral_partialV hp.2.1 hD (hf.sub hg) hm
  change (∫ x in u..v, partialV (CentreExt.centreTriangle 0 d) (delta f g) (u, x)) =
    delta f g (u, v) - delta f g (u, u) at hi
  linarith

/-- Graph node GT-18p#flux-identity-and-source:
the closed centre triangle is compact. -/
theorem isCompact_centreTriangle (d : ℝ) : IsCompact (CentreExt.centreTriangle 0 d) := by
  have hc : IsClosed (CentreExt.centreTriangle 0 d) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
  intro p hp
  exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩

/-- Graph node GT-18p#flux-identity-and-source:
a `C¹` quantity vanishing on the diagonal is uniformly bounded by the null coordinate gap. -/
theorem exists_gap_bound_of_diagonal_zero {d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (CentreExt.centreTriangle 0 d))
    (hz : ∀ t ∈ Icc 0 d, f (t, t) = 0) :
    ∃ C ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d, |f p| ≤ C * (p.2 - p.1) := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero
    (CentreExt.convex_centreTriangle 0 d) (isCompact_centreTriangle d)
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro p hp
  have hdiag : (p.1, p.1) ∈ CentreExt.centreTriangle 0 d :=
    ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩
  have hi := (lipschitzOnWith_iff_norm_sub_le.mp hK) hp hdiag
  rw [hz p.1 ⟨hp.1, hp.2.1.trans hp.2.2⟩, sub_zero] at hi
  have he : ‖p - (p.1, p.1)‖ = p.2 - p.1 := by
    simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
    exact hp.2.1
  simpa only [Real.norm_eq_abs, he] using hi

/-- Graph node GT-18p#flux-identity-and-source:
GT-04 scalar parity and classical `C²` regularity give a uniform scalar parity-gap bound. -/
theorem gt18p_scalar_gap_bound {Λ d : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hRC : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ) :
    ∃ C ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d,
      |partialU (CentreExt.centreTriangle 0 d) φ p -
        partialV (CentreExt.centreTriangle 0 d) φ p| ≤ C * (p.2 - p.1) := by
  have hu := contDiffOn_partialU (n := 1) h.2.2.2.2.1 h.2.1
  have hv := contDiffOn_partialV (n := 1) h.2.2.2.2.1 h.2.1
  apply exists_gap_bound_of_diagonal_zero (hu.sub hv)
  intro t ht
  exact sub_eq_zero.mpr (BPIds2.gt04_centre_scalarParity hRC ⟨ht.1, le_rfl, ht.2⟩)

/-- Graph node GT-18p#flux-identity-and-source:
GT-04 and classical radius regularity bound the time derivative by the coordinate gap. -/
theorem gt18p_radius_time_gap_bound {Λ d : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hRC : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ) :
    ∃ C ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d,
      |partialT (CentreExt.centreTriangle 0 d) r p| ≤ C * (p.2 - p.1) := by
  have hr : ContDiffOn ℝ 2 r (CentreExt.centreTriangle 0 d) :=
    h.2.2.2.1.of_le (by norm_num)
  have hu := contDiffOn_partialU (n := 1) hr h.2.1
  have hv := contDiffOn_partialV (n := 1) hr h.2.1
  apply exists_gap_bound_of_diagonal_zero (hu.add hv)
  intro t ht
  have hi := (BPIds2.gt04_centre_firstOrder hRC ⟨ht.1, le_rfl, ht.2⟩).1
  change partialU (CentreExt.centreTriangle 0 d) r (t, t) +
    partialV (CentreExt.centreTriangle 0 d) r (t, t) = 0
  linarith

/-- Graph node GT-18p#flux-identity-and-source:
the regular-centre slope and continuity supply a positive local radius-to-gap lower bound.
All partials are taken within the original triangle. -/
theorem gt18p_local_radius_lower {Λ d : ℝ} (hd : 0 < d) {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω r φ)
    (hRC : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω r φ) :
    ∃ a > 0, ∃ c > 0, a ≤ d ∧ ∀ p ∈ CentreExt.centreTriangle 0 a,
      c * (p.2 - p.1) ≤ r p := by
  let D := CentreExt.centreTriangle 0 d
  have hzero : ((0 : ℝ), (0 : ℝ)) ∈ D := ⟨le_rfl, le_rfl, hd.le⟩
  have hr : ContDiffOn ℝ 2 r D := h.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) hr h.2.1).continuousOn
  have ha := (BPIds2.gt04_centre_firstOrder hRC hzero).2.1
  let c := partialV D r (0, 0) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c < partialV D r (0, 0) := by dsimp [c]; linarith
  have hev : {p | c < partialV D r p} ∈ nhdsWithin ((0 : ℝ), (0 : ℝ)) D :=
    (hrv _ hzero).eventually (eventually_gt_nhds hc')
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let a := min d (ε / 2)
  have ha' : 0 < a := lt_min hd (by linarith)
  have had : a ≤ d := min_le_left _ _
  have hae : a ≤ ε / 2 := min_le_right _ _
  have hs : CentreExt.centreTriangle 0 a ⊆ D := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hbound : ∀ p ∈ CentreExt.centreTriangle 0 a, c ≤ partialV D r p := by
    intro p hp
    have hball : p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε := by
      rw [Metric.mem_ball, dist_eq_norm, show p - ((0 : ℝ), (0 : ℝ)) = p by simp]
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hp.1, abs_of_nonneg (hp.1.trans hp.2.1), max_eq_right hp.2.1]
      linarith [hp.2.2]
    exact le_of_lt (hb ⟨hball, hs hp⟩)
  refine ⟨a, ha', c, hc, had, ?_⟩
  intro p hp
  have hm : MapsTo (fun x => (p.1, x)) (Icc p.1 p.2) D := by
    intro x hx
    exact hs ⟨hp.1, hx.1, hx.2.trans hp.2.2⟩
  have hi := integral_partialV hp.2.1 h.2.1 (hr.of_le (by norm_num)) hm
  have hct : ContinuousOn (fun x => partialV D r (p.1, x)) (Icc p.1 p.2) :=
    hrv.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hp.2.1 intervalIntegrable_const
    (hct.intervalIntegrable_of_Icc hp.2.1) (fun x hx =>
      hbound (p.1, x) ⟨hp.1, hx.1, hx.2.trans hp.2.2⟩)
  rw [intervalIntegral.integral_const, hi, hRC.radiusZero p.1
    (hs ⟨hp.1, le_rfl, hp.2.1.trans hp.2.2⟩), sub_zero] at hmono
  simpa only [smul_eq_mul, mul_comm] using hmono

/-- Graph node GT-18p#flux-identity-and-source:
on a sufficiently small centre triangle the exact source obeys the requested
structure bound, and the scalar parity and radius time derivative are bounded by `r₁`.
The derivatives remain within the original triangle. Regular-centre premises are the
source's RC condition, represented by the landed GT-04 carrier. -/
theorem gt18p_source_structure_local {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (hRC₁ : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (hRC₂ : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂) :
    ∃ a > 0, ∃ C ≥ 0, a ≤ d ∧ ∀ p ∈ CentreExt.centreTriangle 0 a,
      |scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ p| ≤
        C * (|delta r₁ r₂ p| + |partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p| +
          r₁ p * |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p|) ∧
      |partialT (CentreExt.centreTriangle 0 d) r₁ p| ≤ C * r₁ p ∧
      |partialU (CentreExt.centreTriangle 0 d) φ₂ p -
        partialV (CentreExt.centreTriangle 0 d) φ₂ p| ≤ C * r₁ p := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨a, ha, c, hc, had, hlower⟩ := gt18p_local_radius_lower hd h₁ hRC₁
  obtain ⟨Kφ, hKφ, hφ⟩ := gt18p_scalar_gap_bound h₂ hRC₂
  obtain ⟨Kt, hKt, ht⟩ := gt18p_radius_time_gap_bound h₁ hRC₁
  have hφv := contDiffOn_partialV (n := 1) h₂.2.2.2.2.1 h₂.2.1
  have hφuv := contDiffOn_partialU (n := 0) hφv h₂.2.1
  obtain ⟨Muv, hMuv⟩ := (isCompact_centreTriangle d).bddAbove_image hφuv.continuousOn.abs
  obtain ⟨Mv, hMv⟩ := (isCompact_centreTriangle d).bddAbove_image hφv.continuousOn.abs
  have hφc := div_nonneg hKφ hc.le
  have htc := div_nonneg hKt hc.le
  let C := 2 * |Muv| + |Mv| + Kφ / c + Kt / c + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCuv : 2 * |Muv| ≤ C := by dsimp [C]; linarith [abs_nonneg Mv]
  have hCv : |Mv| ≤ C := by dsimp [C]; linarith [abs_nonneg Muv]
  have hCφ : Kφ / c ≤ C := by dsimp [C]; linarith [abs_nonneg Muv, abs_nonneg Mv]
  have hCt : Kt / c ≤ C := by dsimp [C]; linarith [abs_nonneg Muv, abs_nonneg Mv]
  refine ⟨a, ha, C, hC, had, ?_⟩
  intro p hp
  have hpD : p ∈ D := ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hr : 0 ≤ r₁ p := (mul_nonneg hc.le (sub_nonneg.mpr hp.2.1)).trans (hlower p hp)
  have hpar : |partialU D φ₂ p - partialV D φ₂ p| ≤ (Kφ / c) * r₁ p := by
    have hi := mul_le_mul_of_nonneg_left (hlower p hp) hφc
    have he : (Kφ / c) * (c * (p.2 - p.1)) = Kφ * (p.2 - p.1) := by field_simp
    rw [he] at hi
    exact (hφ p hpD).trans hi
  have htime : |partialT D r₁ p| ≤ (Kt / c) * r₁ p := by
    have hi := mul_le_mul_of_nonneg_left (hlower p hp) htc
    have he : (Kt / c) * (c * (p.2 - p.1)) = Kt * (p.2 - p.1) := by field_simp
    rw [he] at hi
    exact (ht p hpD).trans hi
  have hparC : |partialU D φ₂ p - partialV D φ₂ p| ≤ C * r₁ p :=
    hpar.trans (mul_le_mul_of_nonneg_right hCφ hr)
  have htimeC : |partialT D r₁ p| ≤ C * r₁ p :=
    htime.trans (mul_le_mul_of_nonneg_right hCt hr)
  refine ⟨?_, htimeC, hparC⟩
  have huv : |partialU D (partialV D φ₂) p| ≤ |Muv| :=
    (hMuv ⟨p, hpD, rfl⟩).trans (le_abs_self Muv)
  have hv : |partialV D φ₂ p| ≤ |Mv| :=
    (hMv ⟨p, hpD, rfl⟩).trans (le_abs_self Mv)
  calc
    |scalarSource D r₁ r₂ φ₂ p| ≤
        2 * |delta r₁ r₂ p| * |partialU D (partialV D φ₂) p| +
        |partialT D (delta r₁ r₂) p| * |partialV D φ₂ p| +
        |partialV D (delta r₁ r₂) p| * |partialU D φ₂ p - partialV D φ₂ p| :=
      gt18p_source_abs D r₁ r₂ φ₂ p
    _ ≤ 2 * |delta r₁ r₂ p| * |Muv| +
        |partialT D (delta r₁ r₂) p| * |Mv| +
        |partialV D (delta r₁ r₂) p| * (C * r₁ p) := by gcongr
    _ ≤ C * |delta r₁ r₂ p| + C * |partialT D (delta r₁ r₂) p| +
        C * (r₁ p * |partialV D (delta r₁ r₂) p|) := by
      have h₁' := mul_le_mul_of_nonneg_right hCuv (abs_nonneg (delta r₁ r₂ p))
      have h₂' := mul_le_mul_of_nonneg_right hCv (abs_nonneg (partialT D (delta r₁ r₂) p))
      nlinarith
    _ = _ := by ring

end Gt18p
end CriticalCollapse
