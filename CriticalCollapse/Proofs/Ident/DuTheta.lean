module

public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse
namespace Ident

/-- Graph node P:main-proposition-region-ii#du-theta-equations
(main-2026-12-04.tex L.1323-L1330): auxiliary within-domain square-root chain rule at a
positive area radius. -/
lemma partialU_sqrt_of_pos {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hr : DifferentiableWithinAt ℝ r D p)
    (hrp : 0 < r p) :
    partialU D (fun q => Real.sqrt (r q)) p =
      partialU D r p / (2 * Real.sqrt (r p)) := by
  have h := (Real.hasDerivAt_sqrt (ne_of_gt hrp)).comp_hasFDerivWithinAt p hr.hasFDerivWithinAt
  have hv := h.fderivWithin hD
  have hv' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) hv
  simpa [partialU, Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hv'

/-- Graph node P:main-proposition-region-ii#du-theta-equations
(main-2026-12-04.tex L.1323-L1330): auxiliary within-domain inverse chain rule for the
transport calculation. -/
private lemma partialU_inv_of_ne {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p) (hfp : f p ≠ 0) :
    partialU D (fun q => (f q)⁻¹) p = -(f p)⁻¹ ^ 2 * partialU D f p := by
  have h := (hasFDerivAt_inv' hfp).comp_hasFDerivWithinAt p hf.hasFDerivWithinAt
  have hv := h.fderivWithin hD
  have hv' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) hv
  simpa [partialU, Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc] using hv'

/-- Graph node P:main-proposition-region-ii#du-theta-equations
(main-2026-12-04.tex L.1323-L1330): auxiliary quotient rule for a within-domain `∂ᵤ`. -/
private lemma partialU_div_of_diff {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ f D p)
    (hg : DifferentiableWithinAt ℝ g D p) (hgp : g p ≠ 0) :
    partialU D (fun q => f q / g q) p =
      (partialU D f p * g p - f p * partialU D g p) / g p ^ 2 := by
  have hinvDiff : DifferentiableWithinAt ℝ (fun q => (g q)⁻¹) D p := hg.inv hgp
  have hmul := DoubleNull.partialU_mul hD hf hinvDiff
  have hinv := partialU_inv_of_ne hD hg hgp
  have heq : (fun q => f q / g q) = (fun q => f q * (g q)⁻¹) := by
    funext q
    simp [div_eq_mul_inv]
  rw [heq, hmul, hinv]
  field_simp [hgp]
  ring

/-- Graph node P:main-proposition-region-ii#du-theta-equations
(main-2026-12-04.tex L.1323-L1330): the two pointwise transport equations for `θ` and
`θ² ∂ᵥr` follow from the wave equations on a double-null solution. -/
theorem pDuThetaEquations {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hrp : 0 < r p) (hrv : partialV D r p ≠ 0) :
    (partialU D (Model2.renormDvPhi D r φ) p =
        partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p / partialV D r p -
          Real.sqrt (r p) * partialV D φ p * partialU D (partialV D r) p /
            (partialV D r p) ^ 2 ∧
      partialU D (Model2.renormDvPhi D r φ) p =
        -(Λ / 2) * r p * Model2.renormLapse D Ω2 r p * Model2.renormDvPhi D r φ p -
          (1 / (2 * Real.sqrt (r p))) * partialU D φ p) ∧
    partialU D (fun q => (Model2.renormDvPhi D r φ q) ^ 2 * partialV D r q) p =
      -(Λ / 2) * r p * Model2.renormLapse D Ω2 r p *
          (Model2.renormDvPhi D r φ p) ^ 2 * partialV D r p -
        Model2.renormDvPhi D r φ p * (Real.sqrt (r p))⁻¹ * partialU D φ p * partialV D r p := by
  have hD := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢)
  have hrDiff : DifferentiableWithinAt ℝ r D p :=
    (hr2.differentiableOn (by norm_num)) p hp
  have hrvDiff : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have hφvDiff : DifferentiableWithinAt ℝ (partialV D φ) D p :=
    DoubleNull.differentiableWithinAt_partialV hφ2 hD hp
  have hsqrtDiff : DifferentiableWithinAt ℝ (fun q => Real.sqrt (r q)) D p := by
    exact hrDiff.sqrt (ne_of_gt hrp)
  let θ : ℝ × ℝ → ℝ := Model2.renormDvPhi D r φ
  let γ : ℝ × ℝ → ℝ := Model2.renormLapse D Ω2 r
  have hnumDiff : DifferentiableWithinAt ℝ
      (fun q => Real.sqrt (r q) * partialV D φ q) D p := hsqrtDiff.mul hφvDiff
  have hθDiff : DifferentiableWithinAt ℝ θ D p := by
    dsimp [θ, Model2.renormDvPhi]
    have hmul : DifferentiableWithinAt ℝ
        (fun q => (Real.sqrt (r q) * partialV D φ q) * (partialV D r q)⁻¹) D p := by
      fun_prop
    change DifferentiableWithinAt ℝ
      (fun q => Real.sqrt (r q) * partialV D φ q / partialV D r q) D p
    simpa [div_eq_mul_inv] using hmul
  have hnumDeriv := DoubleNull.partialU_mul (hD p hp) hsqrtDiff hφvDiff
  have hsqrtDeriv := partialU_sqrt_of_pos (hD p hp) hrDiff hrp
  have hquot := partialU_div_of_diff (hD p hp) hnumDiff hrvDiff hrv
  dsimp [θ] at hθDiff hquot ⊢
  have hnumDeriv' : partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p =
      partialU D r p / (2 * Real.sqrt (r p)) * partialV D φ p +
        Real.sqrt (r p) * partialU D (partialV D φ) p := by
    rw [hnumDeriv, hsqrtDeriv]
  rcases hsol.2.2.2.2.2.2 p hp with ⟨hwaveφ, hwaveR, _, _, _⟩
  have hφEq : 2 * r p * partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p := hwaveφ
  have hrEq : 2 * partialU D (partialV D r) p = Λ * Ω2 p * r p := hwaveR
  have hfirstCalc : partialU D (Model2.renormDvPhi D r φ) p =
      partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p / partialV D r p -
        Real.sqrt (r p) * partialV D φ p * partialU D (partialV D r) p /
          (partialV D r p) ^ 2 := by
    change partialU D
      (fun q => Real.sqrt (r q) * partialV D φ q / partialV D r q) p = _
    rw [hquot]
    field_simp [hrv]
  have hfirstEq : partialU D (Model2.renormDvPhi D r φ) p =
      -(Λ / 2) * r p * Model2.renormLapse D Ω2 r p * Model2.renormDvPhi D r φ p -
        (1 / (2 * Real.sqrt (r p))) * partialU D φ p := by
    rw [hfirstCalc, hnumDeriv']
    dsimp [Model2.renormLapse, Model2.renormDvPhi]
    field_simp [hrv, ne_of_gt hrp]
    rw [Real.sq_sqrt (le_of_lt hrp)]
    have hrvu : partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 := by linarith [hrEq]
    rw [hrvu]
    have hφuv : partialU D (partialV D φ) p =
        (-(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p) /
          (2 * r p) := by
      apply (eq_div_iff (by positivity)).2
      linarith [hφEq]
    rw [hφuv]
    field_simp [ne_of_gt hrp, hrv]
    nlinarith [Real.sq_sqrt (le_of_lt hrp)]
  refine ⟨⟨hfirstCalc, hfirstEq⟩, ?_⟩
  have htheta := hfirstEq
  have hthetaSq : partialU D (fun q => (Model2.renormDvPhi D r φ q) ^ 2) p =
      2 * Model2.renormDvPhi D r φ p * partialU D (Model2.renormDvPhi D r φ) p :=
    DoubleNull.partialU_sq (hD p hp) hθDiff
  have hprod := DoubleNull.partialU_mul (hD p hp)
    (hθDiff.pow 2) hrvDiff
  have hthetaSq' : partialU D (Model2.renormDvPhi D r φ ^ 2) p =
      2 * Model2.renormDvPhi D r φ p * partialU D (Model2.renormDvPhi D r φ) p := by
    have heq : Set.EqOn (fun q => (Model2.renormDvPhi D r φ q) ^ 2)
        (Model2.renormDvPhi D r φ ^ 2) D := by
      intro q hq
      rfl
    have hc := DoubleNull.partialU_congr heq hp
    exact hc.symm.trans hthetaSq
  rw [hthetaSq', htheta] at hprod
  dsimp [Model2.renormDvPhi, Model2.renormLapse] at hprod ⊢
  field_simp [hrv, ne_of_gt hrp] at hprod ⊢
  have hrvu : partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 := by linarith [hrEq]
  rw [hrvu] at hprod
  rw [Real.sq_sqrt (le_of_lt hrp)] at hprod ⊢
  nlinarith [hprod]

end Ident
end CriticalCollapse
