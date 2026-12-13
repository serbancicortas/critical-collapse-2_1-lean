module

public import CriticalCollapse.Proofs.SideS2.DerivativeBounds

/-! # Integrable majorants for GT-CT-S3a
Source: L.241–244.
The estimates also cover the reversed inner intervals needed in a neighbourhood of the outer endpoint.
-/

@[expose] public section
namespace CriticalCollapse.SideS2

open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK CriticalCollapse.SideS

/-- Graph node GT-CT-S3a (L.241–244): `z ≥ 1` and a uniform radial `z` derivative bound
on either orientation of the inner interval when `σ ≤ 4ρ`. -/
lemma sideZ_bounds_reversed {ρ σ s : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hσρ : σ ≤ 4 * ρ) (hs : s ∈ uIcc (-(ρ - σ)) (ρ - σ)) :
    1 ≤ sideZ ρ σ s ∧ |sZr σ ρ s| ≤ 21 / σ := by
  have hs2 : s ^ 2 ≤ (ρ - σ) ^ 2 := by
    rcases le_total σ ρ with h | h
    · rw [uIcc_of_le (by linarith)] at hs
      nlinarith [mul_nonneg (show 0 ≤ s + (ρ - σ) by linarith [hs.1])
        (show 0 ≤ (ρ - σ) - s by linarith [hs.2])]
    · rw [uIcc_of_ge (by linarith)] at hs
      nlinarith [mul_nonneg (show 0 ≤ s - (ρ - σ) by linarith [hs.1])
        (show 0 ≤ -(ρ - σ) - s by linarith [hs.2])]
  have hσ2 : σ ^ 2 ≤ 16 * ρ ^ 2 := by
    have h := pow_le_pow_left₀ hσ.le hσρ 2
    nlinarith
  constructor
  · rw [sideZ, le_div_iff₀ (by positivity)]
    nlinarith
  · unfold sZr
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ρ ^ 2 * σ),
      div_le_div_iff₀ (by positivity) hσ]
    have hn : |ρ ^ 2 - σ ^ 2 + s ^ 2| ≤ 42 * ρ ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [mul_pos hρ hσ, sq_nonneg s]
    nlinarith

/-- Graph node GT-CT-S3a (L.241): a radial kernel derivative bound that remains
valid across the moving outer endpoint. -/
lemma abs_sideK1R_le_reversed {ρ σ s : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (hσρ : σ ≤ 4 * ρ) (hs : s ∈ uIcc (-(ρ - σ)) (ρ - σ)) :
    |sideK1R ρ σ s| ≤ sideKappa ρ σ * (1 / (2 * ρ) + 21 / (8 * σ)) := by
  obtain ⟨hz, hzr⟩ := sideZ_bounds_reversed hρ hσ hσρ hs
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hK : |sideK1 ρ σ s| ≤ sideKappa ρ σ := by
    unfold sideK1
    rw [(sideP1Ext_eq hz).1, ← legendreP_eq_ext hz, abs_mul,
      abs_of_nonneg hκ, abs_of_pos (legendreP_pos hz)]
    exact (mul_le_mul_of_nonneg_left (legendreP_le_one hz) hκ).trans_eq (mul_one _)
  have hD : |sideP1ExtD (sideZ ρ σ s)| ≤ 1 / 8 := by
    rw [(sideP1Ext_eq hz).2]
    exact (legendrePExt_deriv_bounds hz).2
  unfold sideK1R
  calc
    _ ≤ |-sideK1 ρ σ s / (2 * ρ)| +
      |sideKappa ρ σ * sideP1ExtD (sideZ ρ σ s) * sZr σ ρ s| := abs_add_le _ _
    _ = |sideK1 ρ σ s| / (2 * ρ) +
      sideKappa ρ σ * |sideP1ExtD (sideZ ρ σ s)| * |sZr σ ρ s| := by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * ρ),
        abs_mul, abs_mul, abs_of_nonneg hκ]
    _ ≤ sideKappa ρ σ / (2 * ρ) + sideKappa ρ σ * (1 / 8) * (21 / σ) := by
      gcongr
    _ = _ := by ring

/-- Graph node GT-CT-S3a (L.244): the characteristic kernel prefactor has a
uniform `σ^(-1/2)` majorant in a positive radial neighbourhood. -/
lemma sideKappa_le_local {R ρ σ : ℝ} (hR : 0 < R) (hρ : R / 2 ≤ ρ) (hσ : 0 < σ) :
    sideKappa ρ σ ≤ (1 / 2) * (R / 2) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ)) := by
  unfold sideKappa
  have h := Real.rpow_le_rpow_of_nonpos (show 0 < (R / 2) * σ by positivity)
    (mul_le_mul_of_nonneg_right hρ hσ.le) (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
  calc
    _ ≤ (1 / 2) * ((R / 2) * σ) ^ (-(1 / 2 : ℝ)) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ R / 2) hσ.le]; ring

/-- Graph node GT-CT-S3a (L.241–244): the radial inner formula has an
integrable bound even when the inner interval reverses near the outer endpoint. -/
lemma abs_radialFormula_le_reversed {g : ℝ × ℝ → ℝ} {M ρ σ t : ℝ}
    (hgM : ∀ p, |g p| ≤ M) (hρ : 0 < ρ) (hσ : 0 < σ) (hσρ : σ ≤ 4 * ρ) :
    |sideKappa ρ σ * (g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ))) +
      ∫ s in -(ρ - σ)..(ρ - σ), sideK1R ρ σ s * g (σ, t - s)| ≤
      sideKappa ρ σ * (7 + 105 * ρ / (4 * σ)) * M := by
  have hM : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hgM _)
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hC : 0 ≤ sideKappa ρ σ * (1 / (2 * ρ) + 21 / (8 * σ)) * M := by positivity
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(ρ - σ)) (b := ρ - σ)
    (C := sideKappa ρ σ * (1 / (2 * ρ) + 21 / (8 * σ)) * M)
    (f := fun s => sideK1R ρ σ s * g (σ, t - s)) (fun s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_sideK1R_le_reversed hρ hσ hσρ (uIoc_subset_uIcc hs))
        (hgM _) (abs_nonneg _) (by positivity))
  rw [Real.norm_eq_abs, show ρ - σ - -(ρ - σ) = 2 * (ρ - σ) by ring,
    abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hi
  have hl : |ρ - σ| ≤ 5 * ρ := by rw [abs_le]; constructor <;> linarith
  have he : |g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ))| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith [hgM (σ, t - (ρ - σ)), hgM (σ, t + (ρ - σ))])
  calc
    _ ≤ |sideKappa ρ σ * (g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ)))| +
      |∫ s in -(ρ - σ)..(ρ - σ), sideK1R ρ σ s * g (σ, t - s)| := abs_add_le _ _
    _ ≤ sideKappa ρ σ * (2 * M) +
      (2 * |ρ - σ|) * (sideKappa ρ σ * (1 / (2 * ρ) + 21 / (8 * σ)) * M) := by
      rw [abs_mul, abs_of_nonneg hκ]
      exact add_le_add (mul_le_mul_of_nonneg_left he hκ) (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hi)
    _ ≤ sideKappa ρ σ * (2 * M) +
      (2 * (5 * ρ)) * (sideKappa ρ σ * (1 / (2 * ρ) + 21 / (8 * σ)) * M) := by gcongr
    _ = _ := by field_simp; ring

/-- The local integrable majorant `C(R,M) σ^(-1/2)` used in the dominated-convergence
step. The deliberately coarse coefficient is only used locally. -/
noncomputable def radialMajorant (R M σ : ℝ) : ℝ :=
  (67 / 2) * R * (R / 2) ^ (-(1 / 2 : ℝ)) * M * σ ^ (-(1 / 2 : ℝ))

/-- Graph node GT-CT-S3a (L.244): the local majorant is integrable at the lower endpoint. -/
lemma intervalIntegrable_radialMajorant (R M a b : ℝ) :
    IntervalIntegrable (radialMajorant R M) volume a b := by
  unfold radialMajorant
  exact (intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ)) (a := a) (b := b)).const_mul _

/-- Graph node GT-CT-S3a (L.244): the weighted radial formula is uniformly dominated
on a positive radial neighbourhood, including the moving outer endpoint. -/
lemma abs_mul_radialFormula_le {g : ℝ × ℝ → ℝ} {M R ρ σ t : ℝ}
    (hgM : ∀ p, |g p| ≤ M) (hR : 0 < R)
    (hρ : ρ ∈ Icc (R / 2) (2 * R)) (hσ : σ ∈ Ioc 0 (2 * R)) :
    |σ * (sideKappa ρ σ * (g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ))) +
      ∫ s in -(ρ - σ)..(ρ - σ), sideK1R ρ σ s * g (σ, t - s))| ≤ radialMajorant R M σ := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by linarith) hρ.1
  have hM : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hgM _)
  have hκ : 0 ≤ sideKappa ρ σ := by
    unfold sideKappa
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg hρ0.le hσ.1.le) _)
  have hF := abs_radialFormula_le_reversed (t := t) hgM hρ0 hσ.1 (by linarith [hσ.2, hρ.1])
  rw [abs_mul, abs_of_pos hσ.1]
  calc
    _ ≤ σ * (sideKappa ρ σ * (7 + 105 * ρ / (4 * σ)) * M) :=
      mul_le_mul_of_nonneg_left hF hσ.1.le
    _ = sideKappa ρ σ * (7 * σ + 105 * ρ / 4) * M := by field_simp [ne_of_gt hσ.1]
    _ ≤ sideKappa ρ σ * (67 * R) * M := by
      apply mul_le_mul_of_nonneg_right _ hM
      apply mul_le_mul_of_nonneg_left _ hκ
      linarith [hσ.2, hρ.2]
    _ ≤ ((1 / 2) * (R / 2) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) * (67 * R) * M := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sideKappa_le_local hR hρ.1 hσ.1) (by positivity)) hM
    _ = _ := by unfold radialMajorant; ring

end CriticalCollapse.SideS2
