module

public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula
public import CriticalCollapse.Proofs.Ria279.LapseRestriction
public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Rij276 Ria279

/-- K5f. The shifted, anomaly-corrected second log-lapse estimate
implies the two crude second derivative bounds. The anomaly is allowed
at the crude scale, with a separate coefficient. -/
theorem r63b4_crudeSecondOutgoingLapse {G : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {c Λ A B C H : ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG : G ⊆ D0)
    (hc : c^2 ≤ 1) (hB : 0 ≤ B) {p : ℝ × ℝ} (hp : p ∈ G) (hu : |p.1| ≤ 1) :
    let X := |p.1|/|p.2|
    let L := logLapseError Ω c
    let C₂ := B+H+|Λ|/2+1
    Ω p ≤ A*X^(c^2) →
    |partialV G (fun q => Real.log (Ω q)) p| ≤ C/|p.2| →
    |partialV G (partialV G L) p+Λ/2| ≤ B*X^(c^2+1)+H/|p.2|^2 →
    |partialV G (partialV G (fun q => Real.log (Ω q))) p| ≤ C₂/|p.2|^2 ∧
    |partialV G (partialV G Ω) p| ≤ A*(C₂+C^2)*X^(c^2)/|p.2|^2 := by
  intro X L C₂ hΩ hFirst hError
  have hp0 := hG hp
  have hV : 0 < |p.2| := abs_pos.mpr hp0.2.ne
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
    exact neg_le_neg hp0.1
  have hV1 := hVU.trans hu
  have hV2 : |p.2|^2 ≤ 1 := by nlinarith only [hV1,mul_nonneg hV.le (sub_nonneg.mpr hV1)]
  have hX1 : 1 ≤ X := by exact (le_div_iff₀ hV).2 (by simpa using hVU)
  have hX2 : X^(c^2+1) ≤ 1/|p.2|^2 := by
    calc
      _ ≤ X^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hc])
      _ = |p.1|^2/|p.2|^2 := by rw [Real.rpow_two]; exact div_pow _ _ _
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [hu,mul_nonneg (abs_nonneg p.1) (sub_nonneg.mpr hu)]
  have hΛ2 : |Λ|/2 ≤ (|Λ|/2)/|p.2|^2 :=
    (le_div_iff₀ (sq_pos_of_pos hV)).2
      (mul_le_of_le_one_right (by positivity) hV2)
  have hΩpos (q : ℝ × ℝ) (hq : q ∈ G) := hs.2.2.2.2.2.1 q hq
  let ℓ := fun q => Real.log (Ω q)
  let g := fun q => Real.log (lapse c q)
  have hℓ : ContDiffOn ℝ 2 ℓ G := hs.2.2.1.log (fun q hq => (hΩpos q hq).ne')
  have href := garfExact_solution c 2 le_rfl
  have hg : ContDiffOn ℝ 2 g D0 := href.2.2.1.log (fun q hq => (href.2.2.2.2.2.1 q hq).ne')
  have hAbsC : |c| ≤ 1 := by
    rwa [← sq_le_sq₀ (abs_nonneg c) zero_le_one,sq_abs,one_pow]
  have hRefBound : |partialV G (partialV G g) p| ≤ 1/|p.2|^2 := by
    rw [ribLapse2_second_restrict hG hs.2.1 href.2.1 hg hp]
    have h := (GarfEight.garfEight_sourceBounds c hAbsC hp0).2.2.2.2.2.2.2
    simpa only [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg (abs_nonneg p.2),
      Real.rpow_two,one_div] using h
  have hIdentity := ribLapse2_second_sub hs.2.1 hℓ (hg.mono hG) hp
  change partialV G (partialV G L) p = partialV G (partialV G ℓ) p-
    partialV G (partialV G g) p at hIdentity
  have hDecomp : partialV G (partialV G ℓ) p =
      (partialV G (partialV G L) p+Λ/2)+partialV G (partialV G g) p-Λ/2 := by
    linarith only [hIdentity]
  have hLog : |partialV G (partialV G ℓ) p| ≤ C₂/|p.2|^2 := by
    rw [hDecomp]
    calc
      _ ≤ (|partialV G (partialV G L) p+Λ/2|+|partialV G (partialV G g) p|)+|Λ/2| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (B*(1/|p.2|^2)+H/|p.2|^2)+(1/|p.2|^2)+(|Λ|/2)/|p.2|^2 := by
        rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact add_le_add (add_le_add (hError.trans (add_le_add
          (mul_le_mul_of_nonneg_left hX2 hB) le_rfl)) hRefBound) hΛ2
      _ = _ := by dsimp only [C₂]; ring
  refine ⟨hLog,?_⟩
  have hSquare : (partialV G ℓ p)^2 ≤ C^2/|p.2|^2 := by
    rw [← div_pow,← sq_abs (partialV G ℓ p)]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hFirst)).2 hFirst
  rw [ribLapse2_second_formula hs.2.1 hs.2.2.1 hΩpos hp,abs_mul,abs_of_pos (hΩpos p hp)]
  calc
    _ ≤ Ω p*(|partialV G (partialV G ℓ) p|+(partialV G ℓ p)^2) := by
      apply mul_le_mul_of_nonneg_left _ (hΩpos p hp).le
      have hTri := abs_add_le (partialV G (partialV G ℓ) p) ((partialV G ℓ p)^2)
      have hSquareAbs : |(partialV G ℓ p)^2| = (partialV G ℓ p)^2 :=
        abs_of_nonneg (sq_nonneg _)
      rw [hSquareAbs] at hTri
      exact hTri
    _ ≤ (A*X^(c^2))*(C₂/|p.2|^2+C^2/|p.2|^2) :=
      mul_le_mul hΩ (add_le_add hLog hSquare) (by positivity) ((hΩpos p hp).le.trans hΩ)
    _ = _ := by ring

end CriticalCollapse.RrChainA
