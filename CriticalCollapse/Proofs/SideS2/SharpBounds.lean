module

public import CriticalCollapse.Proofs.SideS2.OuterDerivative

/-! # The sharp radial estimate in GT-CT-S3a
Source: L.241–242.
-/

@[expose] public section
namespace CriticalCollapse.SideS2

open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK CriticalCollapse.SideS

/-- The pointwise elementary radial majorant in source L.242. -/
noncomputable def radialSharpMajorant (ρ M σ : ℝ) : ℝ :=
  ((3 / 2) * ρ ^ (-(1 / 2 : ℝ)) * σ ^ (1 / 2 : ℝ) +
    (1 / 8) * ρ ^ (1 / 2 : ℝ) * σ ^ (-(1 / 2 : ℝ))) * M

/-- Graph node GT-CT-S3a (L.242): the weighted inner radial bound is exactly
the sum of the two elementary power majorants in the source. -/
lemma weighted_kappa_eq {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    σ * sideKappa ρ σ * (3 + ρ / (4 * σ)) =
      (3 / 2) * ρ ^ (-(1 / 2 : ℝ)) * σ ^ (1 / 2 : ℝ) +
        (1 / 8) * ρ ^ (1 / 2 : ℝ) * σ ^ (-(1 / 2 : ℝ)) := by
  have hp (r : ℝ) (hr : 0 < r) : r ^ (-(1 / 2 : ℝ)) * r = r ^ (1 / 2 : ℝ) := by
    calc
      _ = r ^ (-(1 / 2 : ℝ)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hr _ _).symm
      _ = _ := by norm_num
  rw [sideKappa, Real.mul_rpow hρ.le hσ.le]
  calc
    _ = (3 / 2) * ρ ^ (-(1 / 2 : ℝ)) * (σ ^ (-(1 / 2 : ℝ)) * σ) +
      (1 / 8) * (ρ ^ (-(1 / 2 : ℝ)) * ρ) * σ ^ (-(1 / 2 : ℝ)) := by
      field_simp [hσ.ne']; ring
    _ = _ := by rw [hp σ hσ, hp ρ hρ]

/-- Graph node GT-CT-S3a (L.242): evaluation of the two elementary power integrals
gives precisely `(5/4)ρ M`. -/
lemma integral_radialSharpMajorant {ρ : ℝ} (hρ : 0 < ρ) (M : ℝ) :
    (∫ σ in (0 : ℝ)..ρ, radialSharpMajorant ρ M σ) = (5 / 4) * ρ * M := by
  have h₁ : IntervalIntegrable (fun σ : ℝ => σ ^ (1 / 2 : ℝ)) volume 0 ρ :=
    intervalIntegrable_rpow' (by norm_num)
  have h₂ : IntervalIntegrable (fun σ : ℝ => σ ^ (-(1 / 2 : ℝ))) volume 0 ρ :=
    intervalIntegrable_rpow' (by norm_num)
  unfold radialSharpMajorant
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (h₁.const_mul _) (h₂.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : -1 < (1 / 2 : ℝ))),
    integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  norm_num
  have hp₁ : ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (3 / 2 : ℝ) = ρ := by
    rw [← Real.rpow_add hρ]; norm_num
  have hp₂ : ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) = ρ := by
    rw [← Real.rpow_add hρ]; norm_num
  left
  linear_combination hp₁ + (1 / 4 : ℝ) * hp₂

/-- Graph node GT-CT-S3a (L.242): the radial formula satisfies the asserted
`5/4` estimate for continuous bounded data. -/
theorem abs_sideSR_le_global {g : ℝ × ℝ → ℝ} {M ρ t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hρ : 0 ≤ ρ) :
    |sideSR g (ρ, t)| ≤ (5 / 4) * ρ * M := by
  rcases hρ.eq_or_lt with hρ | hρ
  · subst ρ; simp [sideSR]
  have hi := (hasDerivAt_fixedOuter hg hgM hρ (a := ρ) hρ.le le_rfl t).1
  have hmajor : IntervalIntegrable (radialSharpMajorant ρ M) volume 0 ρ := by
    exact (((intervalIntegrable_rpow' (by norm_num : -1 < (1 / 2 : ℝ))).const_mul _).add
      ((intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).const_mul _)).mul_const M
  have hb : ∀ σ ∈ Icc (0 : ℝ) ρ,
      |σ * sideWR1 g ρ σ t| ≤ radialSharpMajorant ρ M σ := by
    intro σ hσ
    rcases hσ.1.eq_or_lt with hs | hs
    · subst σ; simp [radialSharpMajorant]
    rw [abs_mul, abs_of_pos hs, sideWR1_eq hs hσ.2 g]
    calc
      _ ≤ σ * (sideKappa ρ σ * (3 + ρ / (4 * σ)) * M) :=
        mul_le_mul_of_nonneg_left (abs_sideWR_le hg hgM hs hσ.2) hs.le
      _ = radialSharpMajorant ρ M σ := by
        rw [show σ * (sideKappa ρ σ * (3 + ρ / (4 * σ)) * M) =
          (σ * sideKappa ρ σ * (3 + ρ / (4 * σ))) * M by ring, weighted_kappa_eq hρ hs]
        rfl
  calc
    _ ≤ ∫ σ in (0 : ℝ)..ρ, |σ * sideWR1 g ρ σ t| :=
      intervalIntegral.abs_integral_le_integral_abs hρ.le
    _ ≤ ∫ σ in (0 : ℝ)..ρ, radialSharpMajorant ρ M σ :=
      intervalIntegral.integral_mono_on hρ.le hi.abs hmajor hb
    _ = _ := integral_radialSharpMajorant hρ M

/-- Graph node GT-CT-S3a (L.240): the radial inner formula only uses the sideways past. -/
lemma sideWR1_congr {t₀ δ ρ σ t : ℝ} {g h : ℝ × ℝ → ℝ}
    (he : EqOn g h (sideTriangle t₀ δ)) (hp : (ρ, t) ∈ sideTriangle t₀ δ)
    (hσ : σ ∈ Icc 0 ρ) : sideWR1 g ρ σ t = sideWR1 h ρ σ t := by
  have hl : 0 ≤ ρ - σ := sub_nonneg.mpr hσ.2
  have hm : (σ, t - (ρ - σ)) ∈ sideTriangle t₀ δ :=
    sideTriangle_cone hp hσ (by rw [abs_of_nonneg hl])
  have hp' : (σ, t + (ρ - σ)) ∈ sideTriangle t₀ δ := by
    simpa only [sub_neg_eq_add] using sideTriangle_cone hp hσ
      (s := -(ρ - σ)) (by rw [abs_neg, abs_of_nonneg hl])
  unfold sideWR1
  rw [he hm, he hp']
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  simp only [he (sideTriangle_cone hp hσ (abs_le.2 hs))]

/-- Graph node GT-CT-S3a (L.242): the radial outer formula is local to the triangle. -/
lemma sideSR_congr {t₀ δ : ℝ} {g h : ℝ × ℝ → ℝ}
    (he : EqOn g h (sideTriangle t₀ δ)) {p : ℝ × ℝ}
    (hp : p ∈ sideTriangle t₀ δ) : sideSR g p = sideSR h p := by
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hp.1] at hσ
  simp only [sideWR1_congr he hp hσ]

/-- Graph node GT-CT-S3a, radial clause (L.228–231): continuous triangle data
have the stated within-slice radial derivative and its sharp bound. -/
theorem gtCtS3a_radial {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    ∀ p ∈ sideTriangle t₀ δ,
      HasDerivWithinAt (fun r => sideS g (r, p.2)) (sideSR g p)
        {r | (r, p.2) ∈ sideTriangle t₀ δ} p.1 ∧
      |sideSR g p| ≤ (5 / 4) * p.1 * sideC0Norm t₀ δ g := by
  intro p hp
  rcases hp.1.eq_or_lt with hp0 | hp0
  · rcases p with ⟨r, t⟩
    change 0 = r at hp0
    subst r
    have h := (hasFDerivWithinAt_sideS_center hg (t := t)).comp_hasDerivWithinAt 0
      ((hasDerivWithinAt_id 0 {r | (r, t) ∈ sideTriangle t₀ δ}).prodMk
        (hasDerivWithinAt_const 0 {r | (r, t) ∈ sideTriangle t₀ δ} t)) (fun r hr => hr)
    simpa only [sideSR, Prod.fst_zero, intervalIntegral.integral_same, zero_apply,
      zero_mul, mul_zero, abs_zero, le_refl, Function.comp_def, id_eq] using And.intro h (le_refl (0 : ℝ))
  have hδ : 0 ≤ δ := by linarith [hp.2.1]
  let ge : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hge : Continuous ge :=
    hg.comp_continuous (continuous_sideProject t₀ δ) (fun q => sideProject_mem hδ q)
  have hgeM : ∀ q, |ge q| ≤ sideC0Norm t₀ δ g :=
    fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)
  have he : EqOn ge g (sideTriangle t₀ δ) := fun q hq => by
    simp only [ge, sideProject_eq_self hq]
  have hd := (hasDerivAt_sideS_radial_global hge hgeM hp0 p.2).hasDerivWithinAt
    (s := {r | (r, p.2) ∈ sideTriangle t₀ δ})
  have hb := abs_sideSR_le_global (t := p.2) hge hgeM hp0.le
  rw [sideSR_congr he hp] at hd hb
  exact ⟨hd.congr (fun r hr => (sideS_congr he hr).symm) (sideS_congr he hp).symm, hb⟩

end CriticalCollapse.SideS2
