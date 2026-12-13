module

public import CriticalCollapse.Proofs.Flat.FLA

/-!
# The local C^m clause for the flat arcsine average (FL-A)

Source: L.1055 and L.1014, with the local interval
convention from L.82–86; the exact reading is amendment.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set intervalIntegral
open scoped ENNReal

/-- : the sideways triangle in `(rho,t)` coordinates
for `J = [t₀,t₀+δ]`. -/
def flatTriangle (t₀ δ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ δ / 2 ∧ t₀ + p.1 ≤ p.2 ∧ p.2 ≤ t₀ + δ - p.1}

/-- A within-triangle coordinate derivative in the `rho`
direction. -/
noncomputable def flatDρ (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => fderivWithin ℝ f S p ((1 : ℝ), (0 : ℝ))

/-- A within-triangle coordinate derivative in the `t` direction. -/
noncomputable def flatDt (S : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => fderivWithin ℝ f S p ((0 : ℝ), (1 : ℝ))

/--: an ordered coordinate partial derivative, with every differentiation
performed within the named triangle. `true` selects `rho`; `false` selects `t`. -/
noncomputable def flatWordDerivative (S : Set (ℝ × ℝ)) :
    List Bool → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | [], f => f
  | true :: w, f => flatWordDerivative S w (flatDρ S f)
  | false :: w, f => flatWordDerivative S w (flatDt S f)

/--: the order-`j` seminorm, expressed as the supremum over the finitely many
ordered coordinate words and all points of the triangle. Under `C^j`, commuting partials makes
this equal to the source's maximum over multi-indices of length `j`. -/
noncomputable def flatOrderSemi (t₀ δ : ℝ) (j : ℕ) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ w : Fin j → Bool, ⨆ p : ℝ × ℝ, ⨆ (_ : p ∈ flatTriangle t₀ δ),
    ENNReal.ofReal |flatWordDerivative (flatTriangle t₀ δ) (List.ofFn w) f p|

/--: the max-over-orders `C^m` norm on `Delta_J`; the finite supremum over
`j ≤ m` is the same maximum convention as the source. -/
noncomputable def flatCmNorm (t₀ δ : ℝ) (m : ℕ) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ j : Fin (m + 1), flatOrderSemi t₀ δ j.1 f

/--: the order-`j` one-dimensional interval seminorm, using the within-interval
`j`th derivative. -/
noncomputable def flatIntervalOrderSemi (t₀ δ : ℝ) (j : ℕ) (F : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ⨆ (_ : x ∈ Icc t₀ (t₀ + δ)),
    ENNReal.ofReal |iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x|

/--: the max-over-orders `C^m` norm of the source on `J`. -/
noncomputable def flatIntervalCmNorm (t₀ δ : ℝ) (m : ℕ) (F : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ j : Fin (m + 1), flatIntervalOrderSemi t₀ δ j.1 F

/-- with amendment: the zeroth-order bound for `A[F]` on
`Delta_J`, stated using an explicit bound for `F` on `J`. -/
theorem flACm_zero_bound {F : ℝ → ℝ} {t₀ δ M : ℝ}
    (hF : ∀ x ∈ Icc t₀ (t₀ + δ), |F x| ≤ M) :
    ∀ p ∈ flatTriangle t₀ δ, |flatA F p.2 p.1| ≤ M := by
  intro p hp
  obtain ⟨hρ0, hρδ, hleft, hright⟩ := hp
  rw [flatA_eq_theta]
  have hpoint : ∀ θ ∈ uIcc (-(Real.pi / 2)) (Real.pi / 2),
      |F (p.2 + p.1 * Real.sin θ)| ≤ M := by
    intro θ hθ
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    apply hF
    constructor
    · have hs : -1 ≤ Real.sin θ := Real.neg_one_le_sin θ
      have hmul : -p.1 ≤ p.1 * Real.sin θ := by nlinarith [hρ0, hs]
      linarith
    · have hs : Real.sin θ ≤ 1 := Real.sin_le_one θ
      have hmul : p.1 * Real.sin θ ≤ p.1 := by nlinarith [hρ0, hs]
      linarith
  have hinterval : |∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      (1 : ℝ) * F (p.2 + p.1 * Real.sin θ)| ≤ M * Real.pi := by
    have hi : ∀ θ ∈ uIoc (-(Real.pi / 2)) (Real.pi / 2),
        ‖(1 : ℝ) * F (p.2 + p.1 * Real.sin θ)‖ ≤ M := by
      intro θ hθ
      exact (by simpa [Real.norm_eq_abs] using hpoint θ (uIoc_subset_uIcc hθ))
    simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using
      (intervalIntegral.norm_integral_le_of_norm_le_const hi)
  calc
    |(1 / Real.pi) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (1 : ℝ) * F (p.2 + p.1 * Real.sin θ))|
        = (1 / Real.pi) * |∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (1 : ℝ) * F (p.2 + p.1 * Real.sin θ)| := by rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / Real.pi : ℝ))]
    _ ≤ (1 / Real.pi) * (M * Real.pi) := mul_le_mul_of_nonneg_left hinterval (by positivity)
    _ = M := by field_simp

/-- with: the first `rho` derivative of the arcsine average is
the arcsine average with one factor of `s` and one derivative of the source. -/
theorem flACm_rho_formula {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t ρ : ℝ) :
    deriv (fun r => flatA F t r) ρ =
      (1 / Real.pi) * ∫ s in (-1 : ℝ)..1,
        s * deriv F (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hFd, -, hF', -⟩ := flA_derivs hF
  have hθ := (hasDerivAt_theta_rho hFd hF' continuous_const t ρ
    (φ := fun _ : ℝ => (1 : ℝ))).const_mul (1 / Real.pi)
  have hrep : (fun r => flatA F t r) = fun r =>
      (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (1 : ℝ) * F (t + r * Real.sin θ) := by
    funext r
    exact flatA_eq_theta F t r
  rw [hrep]
  rw [hθ.deriv]
  simp only [one_mul]
  rw [← integral_arcsine_weight (fun s => s * deriv F (t + ρ * s))]

/-- with: the first `t` derivative of the arcsine average is
the arcsine average with one derivative of the source. -/
theorem flACm_t_formula {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t ρ : ℝ) :
    deriv (fun s => flatA F s ρ) t =
      (1 / Real.pi) * ∫ s in (-1 : ℝ)..1,
        deriv F (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hFd, -, hF', -⟩ := flA_derivs hF
  have hθ := (hasDerivAt_theta_t hFd hF' continuous_const t ρ
    (φ := fun _ : ℝ => (1 : ℝ))).const_mul (1 / Real.pi)
  have hrep : (fun s => flatA F s ρ) = fun s =>
      (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (1 : ℝ) * F (s + ρ * Real.sin θ) := by
    funext s
    exact flatA_eq_theta F s ρ
  rw [hrep]
  rw [hθ.deriv]
  simp only [one_mul]
  rw [← integral_arcsine_weight (fun s => deriv F (t + ρ * s))]

/-- with: the second `rho` derivative has the factor `s^2`
and the second derivative of the source. -/
theorem flACm_rhorho_formula {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t ρ : ℝ) :
    deriv (fun r => deriv (fun r' => flatA F t r') r) ρ =
      (1 / Real.pi) * ∫ s in (-1 : ℝ)..1,
        s ^ 2 * deriv (deriv F) (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hF1, hF2, hF1c, hF2c⟩ := flA_derivs hF
  have hFirst : (fun r => deriv (fun r' => flatA F t r') r) = fun r =>
      (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.sin θ * deriv F (t + r * Real.sin θ) := by
    funext r
    have hθ := (hasDerivAt_theta_rho hF1 hF1c continuous_const t r
      (φ := fun _ : ℝ => (1 : ℝ))).const_mul (1 / Real.pi)
    have hrep : (fun z => flatA F t z) = fun z =>
        (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (1 : ℝ) * F (t + z * Real.sin θ) := by
      funext z
      exact flatA_eq_theta F t z
    rw [hrep]
    simpa only [one_mul] using hθ.deriv
  have hθ₂ := (hasDerivAt_theta_rho hF2 hF2c
    continuous_sin t ρ (φ := fun θ => Real.sin θ)).const_mul
      (1 / Real.pi)
  rw [hFirst]
  have hder := hθ₂.deriv
  rw [hder]
  calc
    (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.sin θ * Real.sin θ * deriv (deriv F) (t + ρ * Real.sin θ) =
      (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.sin θ ^ 2 * deriv (deriv F) (t + ρ * Real.sin θ) := by
          congr 1
          apply intervalIntegral.integral_congr
          intro θ _
          ring
    _ = (1 / Real.pi) * ∫ s in (-1 : ℝ)..1,
        s ^ 2 * deriv (deriv F) (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [← integral_arcsine_weight (fun s => s ^ 2 * deriv (deriv F) (t + ρ * s))]

/-- with: the second `t` derivative averages `F''` with the
arcsine kernel. -/
theorem flACm_tt_formula {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t ρ : ℝ) :
    deriv (fun s => deriv (fun s' => flatA F s' ρ) s) t =
      (1 / Real.pi) * ∫ s in (-1 : ℝ)..1,
        deriv (deriv F) (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hF1, hF2, hF1c, hF2c⟩ := flA_derivs hF
  have hFirst : (fun s => deriv (fun s' => flatA F s' ρ) s) = fun s =>
      (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (1 : ℝ) * deriv F (s + ρ * Real.sin θ) := by
    funext s
    have hθ := (hasDerivAt_theta_t hF1 hF1c continuous_const s ρ
      (φ := fun _ : ℝ => (1 : ℝ))).const_mul (1 / Real.pi)
    have hrep : (fun z => flatA F z ρ) = fun z =>
        (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (1 : ℝ) * F (z + ρ * Real.sin θ) := by
      funext z
      exact flatA_eq_theta F z ρ
    rw [hrep]
    exact hθ.deriv
  have hθ₂ := (hasDerivAt_theta_t hF2 hF2c continuous_const t ρ
    (φ := fun _ : ℝ => (1 : ℝ))).const_mul (1 / Real.pi)
  rw [hFirst]
  have hder := hθ₂.deriv
  rw [hder]
  simp only [one_mul]
  rw [← integral_arcsine_weight (fun s => deriv (deriv F) (t + ρ * s))]

/-- with: the mixed derivative averages `s * F''` with the
arcsine kernel. -/
theorem flACm_rhot_formula {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (t ρ : ℝ) :
    deriv (fun s => deriv (fun r => flatA F s r) ρ) t =
      (1 / Real.pi) * ∫ s in (-1 : ℝ)..1,
        s * deriv (deriv F) (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨hF1, hF2, hF1c, hF2c⟩ := flA_derivs hF
  have hFirst : (fun s => deriv (fun r => flatA F s r) ρ) = fun s =>
      (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.sin θ * deriv F (s + ρ * Real.sin θ) := by
    funext s
    have hθ := (hasDerivAt_theta_rho hF1 hF1c continuous_const s ρ
      (φ := fun _ : ℝ => (1 : ℝ))).const_mul (1 / Real.pi)
    have hrep : (fun r => flatA F s r) = fun r =>
        (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (1 : ℝ) * F (s + r * Real.sin θ) := by
      funext r
      exact flatA_eq_theta F s r
    rw [hrep]
    simpa only [one_mul] using hθ.deriv
  have hθ₂ := (hasDerivAt_theta_t hF2 hF2c continuous_sin t ρ
    (φ := fun θ => Real.sin θ)).const_mul (1 / Real.pi)
  rw [hFirst]
  have hder := hθ₂.deriv
  rw [hder]
  have hsub := integral_arcsine_weight (fun s => s * deriv (deriv F) (t + ρ * s))
  rw [← hsub]
