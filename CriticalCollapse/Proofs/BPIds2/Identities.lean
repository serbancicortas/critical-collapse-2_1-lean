module

public import CriticalCollapse.Proofs.Ident.MassProp
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.Ident.DuTheta
public import CriticalCollapse.Proofs.Ident.Algebraic

@[expose] public section

namespace CriticalCollapse.BPIds2

open Model2

/-- BP-IDS: mass propagation and both
forms of Ray-v, using the solution carrier and the explicit typing inputs in
 's declaration fix. -/
theorem bpIds_massAndDvLogGamma {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hrv : partialV D r p ≠ 0) (hr0 : 0 ≤ r p) :
    (partialV D (fun q => hawkingMass Λ D Ω2 r q) p =
        -4 * (Ω2 p)⁻¹ * partialU D r p * r p * (partialV D φ p) ^ 2 ∧
      partialU D (fun q => hawkingMass Λ D Ω2 r q) p =
        -4 * (Ω2 p)⁻¹ * partialV D r p * r p * (partialU D φ p) ^ 2) ∧
    partialV D (fun q => Real.log (renormLapse D Ω2 r q)) p =
        r p * (partialV D φ p) ^ 2 / partialV D r p ∧
      r p * (partialV D φ p) ^ 2 / partialV D r p =
        (renormDvPhi D r φ p) ^ 2 * partialV D r p :=
  ⟨Ident.w2_massPropagation hsol hp hpi, Ident.w2DvLogGamma hsol hp hrv hr0⟩

/-- BP-IDS(c): the theta transport identity
on its positive-radius domain, under the stated solution hypothesis. -/
theorem bpIds_duTheta_offCentre {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) (hrv : partialV D r p ≠ 0) :
    partialU D (renormDvPhi D r φ) p =
      -(Λ / 2) * r p * renormLapse D Ω2 r p * renormDvPhi D r φ p -
        (1 / (2 * Real.sqrt (r p))) * partialU D φ p :=
  (Ident.pDuThetaEquations hsol hp hrp hrv).1.2

/-- BP-IDS(b): the mass-flux quotient
where its two displayed denominators, involving the incoming and outgoing radius derivatives,
are both nonzero. -/
theorem bpIds_massQuotient_of_du_ne {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hrv : partialV D r p ≠ 0) (hru : partialU D r p ≠ 0) :
    r p * partialV D φ p ^ 2 / partialV D r p =
      renormLapse D Ω2 r p * partialV D (fun q => hawkingMass Λ D Ω2 r q) p /
        (-4 * partialU D r p) := by
  rw [(Ident.w2_massPropagation hsol hp hpi).1]
  unfold renormLapse
  field_simp [hrv, hru, ne_of_gt (hsol.2.2.2.2.2.1 p hp)]

/-- BP-IDS(e): the wave-radius identity
with its signed cosmological constant, valid for every real constant. -/
theorem bpIds_waveRadius {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrv : partialV D r p ≠ 0) :
    partialU D (partialV D r) p =
      (Λ / 2) * r p * renormLapse D Ω2 r p * partialV D r p := by
  have h := (hsol.2.2.2.2.2.2 p hp).2.1
  unfold renormLapse
  field_simp [hrv]
  nlinarith

/-- BP-IDS(f): the algebraic mass identity
with the signed constant, without imposing an unrecorded sign restriction. -/
theorem bpIds_massAlgebra {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΩ : Ω2 p ≠ 0) :
    1 - hawkingMass Λ D Ω2 r p - Λ * r p ^ 2 =
      -4 * partialU D r p / renormLapse D Ω2 r p := by
  unfold hawkingMass renormLapse
  simp only [div_eq_mul_inv]
  field_simp [hΩ]
  ring


/-- BP-IDS(d): both outgoing transport
forms on their positive-radius domain. The closure-interior input supplies
mixed-partial symmetry for the scalar field with within-domain derivatives. -/
theorem bpIds_dvSqrtDuPhi_offCentre {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hrp : 0 < r p) (hrv : partialV D r p ≠ 0) :
    partialV D (fun q => Real.sqrt (r q) * partialU D φ q) p =
      -(partialU D r p * partialV D φ p) / (2 * Real.sqrt (r p)) ∧
    -(partialU D r p * partialV D φ p) / (2 * Real.sqrt (r p)) =
      -(1 / (2 * r p)) * partialU D r p * partialV D r p * renormDvPhi D r φ p := by
  have hD := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1
  have hd := hr2.differentiableOn (by norm_num) p hp
  have hdu := DoubleNull.differentiableWithinAt_partialU hφ2 hD hp
  have hs : partialV D (fun q => Real.sqrt (r q)) p =
      partialV D r p / (2 * Real.sqrt (r p)) := by
    have hc := (Real.hasDerivAt_sqrt (ne_of_gt hrp)).comp_hasFDerivWithinAt p hd.hasFDerivWithinAt
    have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (hc.fderivWithin (hD p hp))
    simpa [partialV, Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using he
  have hc := DoubleNull.partialU_partialV_comm hφ2 hD hp hpi
  have hw := (hsol.2.2.2.2.2.2 p hp).1
  have hsqr := Real.sq_sqrt (le_of_lt hrp)
  have hsne : Real.sqrt (r p) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hrp)
  constructor
  · rw [DoubleNull.partialV_mul (hD p hp) (hd.sqrt (ne_of_gt hrp)) hdu, hs, ← hc]
    field_simp [hsne]
    rw [hsqr]
    nlinarith [hw]
  · unfold renormDvPhi
    field_simp [hrv, ne_of_gt hrp, hsne]
    rw [hsqr]

/-- BP-IDS(g): the regular/trapped
criterion with the signed cosmological constant, valid without a sign assumption. -/
theorem bpIds_regularTrapped_signed {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΩ : 0 < Ω2 p)
    (hru : partialU D r p < 0) :
    (0 < partialV D r p ↔ hawkingMass Λ D Ω2 r p < 1 - Λ * r p ^ 2) ∧
    (partialV D r p < 0 ↔ 1 - Λ * r p ^ 2 < hawkingMass Λ D Ω2 r p) := by
  have hc : 4 * (Ω2 p)⁻¹ * partialU D r p < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (inv_pos.2 hΩ)) hru
  unfold hawkingMass
  constructor
  · constructor
    · intro hv
      have := mul_neg_of_neg_of_pos hc hv
      nlinarith
    · intro hm
      by_contra! hv
      have := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc) hv
      nlinarith
  · constructor
    · intro hv
      have := mul_pos_of_neg_of_neg hc hv
      nlinarith
    · intro hm
      by_contra! hv
      have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hc) hv
      nlinarith

/-- BP-IDS(e): the exact absolute-value
form under the source branch's nonpositive constant. Its absent graph scope is
recorded explicitly; this is an auxiliary with a distinct name. -/
theorem bpIds_waveRadius_of_nonpos {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hΛ : Λ ≤ 0) {p : ℝ × ℝ} (hp : p ∈ D) (hrv : partialV D r p ≠ 0) :
    partialU D (partialV D r) p =
      -(|Λ| / 2) * r p * renormLapse D Ω2 r p * partialV D r p := by
  rw [bpIds_waveRadius hsol hp hrv, abs_of_nonpos hΛ]
  ring

/-- BP-IDS(f): the exact mass algebra
under the recorded branch-sign scope, without a development premise. -/
theorem bpIds_massAlgebra_of_nonpos {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΩ : Ω2 p ≠ 0) (hΛ : Λ ≤ 0) :
    1 - hawkingMass Λ D Ω2 r p + |Λ| * r p ^ 2 =
      -4 * partialU D r p / renormLapse D Ω2 r p := by
  rw [abs_of_nonpos hΛ]
  convert bpIds_massAlgebra (Λ := Λ) (r := r) (D := D) hΩ using 1
  ring

/-- BP-IDS(g): the exact regular/trapped
threshold under the explicitly recorded branch-sign scope. -/
theorem bpIds_regularTrapped_of_nonpos {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΩ : 0 < Ω2 p)
    (hru : partialU D r p < 0) (hΛ : Λ ≤ 0) :
    (0 < partialV D r p ↔ hawkingMass Λ D Ω2 r p < 1 + |Λ| * r p ^ 2) ∧
    (partialV D r p < 0 ↔ 1 + |Λ| * r p ^ 2 < hawkingMass Λ D Ω2 r p) := by
  simpa [abs_of_nonpos hΛ, sub_eq_add_neg] using bpIds_regularTrapped_signed (Λ := Λ) hΩ hru

end CriticalCollapse.BPIds2
