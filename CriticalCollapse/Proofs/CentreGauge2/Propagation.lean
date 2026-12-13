module

public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section

namespace CriticalCollapse.CentreGauge2

/-- Graph node P:data-at-center-definition#centre-gauge-consequences,
(main-2026-12-04.tex L.819-822): the du mass propagation calculation with
C² radius and C¹ lapse. Proof reused from BPIds2.Centre under its minimal inputs. -/
theorem centreGauge_mass_du_from_radiusRay {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr2 : ContDiffOn ℝ 2 r D) (hΩ1 : ContDiffOn ℝ 1 Ω2 D)
    (hpos : ∀ q ∈ D, 0 < Ω2 q) {p : ℝ × ℝ} (hp : p ∈ D)
    (hwaveR : 2 * partialU D (partialV D r) p = Λ * Ω2 p * r p)
    (hrayU : partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p =
      -((Ω2 p)⁻¹ * r p * partialU D φ p ^ 2)) :
    partialU D (fun q => hawkingMass Λ D Ω2 r q) p =
      -4 * (Ω2 p)⁻¹ * partialV D r p * r p * partialU D φ p ^ 2 := by
  have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D :=
    (hΩ1.inv (fun q hq => (hpos q hq).ne')).of_le (by norm_num)
  have huR : DifferentiableWithinAt ℝ (partialU D r) D p :=
    DoubleNull.differentiableWithinAt_partialU hr2 hD hp
  have hvR : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have hinv : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) D p :=
    (hΩinv.differentiableOn (by norm_num)) p hp
  have hprod : DifferentiableWithinAt ℝ
      (fun q => (Ω2 q)⁻¹ * partialU D r q) D p := hinv.mul huR
  have hF : DifferentiableWithinAt ℝ
      (fun q => (Ω2 q)⁻¹ * partialU D r q * partialV D r q) D p := hprod.mul hvR
  have hrDiff : DifferentiableWithinAt ℝ r D p :=
    (hr2.differentiableOn (by norm_num)) p hp
  have hrSq : DifferentiableWithinAt ℝ (fun q => r q ^ 2) D p := hrDiff.pow 2
  have hFderiv := DoubleNull.partialU_mul (hD p hp) hprod hvR
  have hrSqDeriv := DoubleNull.partialU_sq (hD p hp) hrDiff
  have hconstF := DoubleNull.partialU_mul (hD p hp)
    (differentiableWithinAt_const (c := (4 : ℝ))) hF
  have hconstR := DoubleNull.partialU_mul (hD p hp)
    (differentiableWithinAt_const (c := (-Λ : ℝ))) hrSq
  have hconst1 : partialU D (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := by
    simp [partialU]
  have hconst4 : partialU D (fun _ : ℝ × ℝ => (4 : ℝ)) p = 0 := by
    simp [partialU]
  have hconstΛ : partialU D (fun _ : ℝ × ℝ => -Λ) p = 0 := by
    simp [partialU]
  have hmassForm : (fun q => hawkingMass Λ D Ω2 r q) =
      (fun q => 4 * ((Ω2 q)⁻¹ * partialU D r q * partialV D r q) +
        (-Λ) * r q ^ 2 + 1) := by
    funext q
    simp [hawkingMass]
    ring
  have hAB : DifferentiableWithinAt ℝ
      (fun q => 4 * ((Ω2 q)⁻¹ * partialU D r q * partialV D r q) +
        (-Λ) * r q ^ 2) D p :=
    (DifferentiableWithinAt.const_mul hF (4 : ℝ)).add
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hone : DifferentiableWithinAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) D p :=
    differentiableWithinAt_const (c := (1 : ℝ))
  rw [hmassForm, DoubleNull.partialU_add (hD p hp) hAB hone,
    DoubleNull.partialU_add (hD p hp)
      (DifferentiableWithinAt.const_mul hF (4 : ℝ))
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ)),
    hconstF, hconstR, hconst1, hFderiv, hrSqDeriv]
  simp only [add_zero]
  have hwaveR' : partialU D (partialV D r) p = Λ * Ω2 p * r p / 2 := by
    linarith
  rw [hrayU, hwaveR']
  rw [hconst4, hconstΛ]
  field_simp [ne_of_gt (hpos p hp)]
  ring


/-- Graph node P:data-at-center-definition#centre-gauge-consequences,
(main-2026-12-04.tex L.819-822): the dv mass propagation calculation with
C² radius and C¹ lapse. Proof reused from BPIds2.Centre under its minimal inputs. -/
theorem centreGauge_mass_dv_from_radiusRay {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr2 : ContDiffOn ℝ 2 r D) (hΩ1 : ContDiffOn ℝ 1 Ω2 D)
    (hpos : ∀ q ∈ D, 0 < Ω2 q) {p : ℝ × ℝ} (hp : p ∈ D)
    (hpi : p ∈ closure (interior D))
    (hwaveR : 2 * partialU D (partialV D r) p = Λ * Ω2 p * r p)
    (hrayV : partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p =
      -((Ω2 p)⁻¹ * r p * partialV D φ p ^ 2)) :
    partialV D (fun q => hawkingMass Λ D Ω2 r q) p =
      -4 * (Ω2 p)⁻¹ * partialU D r p * r p * partialV D φ p ^ 2 := by
  have hΩinv : ContDiffOn ℝ 1 (fun q => (Ω2 q)⁻¹) D :=
    (hΩ1.inv (fun q hq => (hpos q hq).ne')).of_le (by norm_num)
  have huR : DifferentiableWithinAt ℝ (partialU D r) D p :=
    DoubleNull.differentiableWithinAt_partialU hr2 hD hp
  have hvR : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV hr2 hD hp
  have hinv : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) D p :=
    (hΩinv.differentiableOn (by norm_num)) p hp
  have hprod : DifferentiableWithinAt ℝ
      (fun q => (Ω2 q)⁻¹ * partialV D r q) D p := hinv.mul hvR
  have hrDiff : DifferentiableWithinAt ℝ r D p :=
    (hr2.differentiableOn (by norm_num)) p hp
  have hrSq : DifferentiableWithinAt ℝ (fun q => r q ^ 2) D p := hrDiff.pow 2
  have hterm : DifferentiableWithinAt ℝ
      (fun q => partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) D p := huR.mul hprod
  have htermDeriv := DoubleNull.partialV_mul (hD p hp) huR hprod
  have hrSqDeriv := DoubleNull.partialV_sq (hD p hp) hrDiff
  have hconst4 : partialV D (fun _ : ℝ × ℝ => (4 : ℝ)) p = 0 := by simp [partialV]
  have hconstΛ : partialV D (fun _ : ℝ × ℝ => -Λ) p = 0 := by simp [partialV]
  have hconst1 : partialV D (fun _ : ℝ × ℝ => (1 : ℝ)) p = 0 := by simp [partialV]
  have hΛsqDeriv := DoubleNull.partialV_mul (hD p hp)
    (differentiableWithinAt_const (c := (-Λ : ℝ))) hrSq
  rw [hconstΛ, hrSqDeriv] at hΛsqDeriv
  have hmassForm : (fun q => hawkingMass Λ D Ω2 r q) =
      (fun q => 4 * (partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) +
        (-Λ) * r q ^ 2 + 1) := by
    funext q
    simp [hawkingMass]
    ring
  have hAB : DifferentiableWithinAt ℝ
      (fun q => 4 * (partialU D r q * ((Ω2 q)⁻¹ * partialV D r q)) +
        (-Λ) * r q ^ 2) D p :=
    (DifferentiableWithinAt.const_mul hterm (4 : ℝ)).add
      (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hone : DifferentiableWithinAt ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) D p :=
    differentiableWithinAt_const (c := (1 : ℝ))
  have hABderiv := DoubleNull.partialV_add (hD p hp)
    (DifferentiableWithinAt.const_mul hterm (4 : ℝ))
    (DifferentiableWithinAt.const_mul hrSq (-Λ : ℝ))
  have hsumderiv := DoubleNull.partialV_add (hD p hp) hAB hone
  rw [hmassForm, hsumderiv, hABderiv]
  rw [DoubleNull.partialV_mul (hD p hp)
      (differentiableWithinAt_const (c := (4 : ℝ))) hterm,
    hconst4, htermDeriv, hΛsqDeriv, hconst1]
  simp only [zero_mul, zero_add, add_zero]
  have hcomm := DoubleNull.partialU_partialV_comm hr2 hD hp hpi
  have hwaveR' : partialV D (partialU D r) p = Λ * Ω2 p * r p / 2 := by
    rw [← hcomm]
    linarith
  rw [hrayV, hwaveR']
  field_simp [ne_of_gt (hpos p hp)]
  ring


end CriticalCollapse.CentreGauge2
