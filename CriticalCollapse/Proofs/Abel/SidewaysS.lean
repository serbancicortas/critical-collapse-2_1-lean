module

public import CriticalCollapse.Proofs.Abel.Legendre
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The sideways Duhamel operator `S t`-commutation

Definitions follow verbatim. This file proves the
differentiation-under-the-integral step of GT-CT-S2 (L.224–226) for globally defined data; the
statement on the closed triangle `Δ_J` is in `SidewaysS2.lean`.
-/

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral Filter Topology

/-- `z(ρ,σ,s) := (ρ² + σ² − s²)/(2ρσ)`. -/
noncomputable def sideZ (ρ σ s : ℝ) : ℝ := (ρ ^ 2 + σ ^ 2 - s ^ 2) / (2 * ρ * σ)

/-- `K(ρ,σ,s) := ½(ρσ)^{−1/2} P(z(ρ,σ,s))` with `P = P_{−1/2}`. -/
noncomputable def sideK (ρ σ s : ℝ) : ℝ :=
  (1 / 2) * (ρ * σ) ^ (-(1 / 2 : ℝ)) * legendreP (sideZ ρ σ s)

/-- `W[g](ρ,σ,t) := ∫_{−ℓ}^{ℓ} K(ρ,σ,s) g(σ, t−s) ds`, `ℓ := ρ − σ`.
Points of the plane are `(ρ, t)` resp. `(σ, τ)`. -/
noncomputable def sideW (g : ℝ × ℝ → ℝ) (ρ σ t : ℝ) : ℝ :=
  ∫ s in -(ρ - σ)..(ρ - σ), sideK ρ σ s * g (σ, t - s)

/-- `S[g](ρ,t) := ∫₀^ρ σ W[g](ρ,σ,t) dσ S[g](0,t) = 0` holds
automatically (empty interval). -/
noncomputable def sideS (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..p.1, σ * sideW g p.1 σ p.2

lemma measurable_legendreP : Measurable legendreP := by
  have hF : StronglyMeasurable (Function.uncurry fun (z θ : ℝ) =>
      (z + √(z ^ 2 - 1) * cos θ) ^ (-(1 / 2 : ℝ))) := by
    refine Measurable.stronglyMeasurable ?_
    exact (measurable_fst.add (((measurable_fst.pow_const 2).sub_const 1).sqrt.mul
      (continuous_cos.measurable.comp measurable_snd))).pow_const _
  have h := hF.integral_prod_right (ν := volume.restrict (Ioc 0 π))
  have e : legendreP = fun z => (1 / π) *
      ∫ θ, (z + √(z ^ 2 - 1) * cos θ) ^ (-(1 / 2 : ℝ)) ∂(volume.restrict (Ioc 0 π)) := by
    funext z; rw [legendreP, intervalIntegral.integral_of_le pi_pos.le]
  rw [e]
  exact measurable_const.mul h.measurable

lemma measurable_sideK (ρ : ℝ) : Measurable fun q : ℝ × ℝ => sideK ρ q.1 q.2 := by
  unfold sideK sideZ
  exact (measurable_const.mul ((measurable_const.mul measurable_fst).pow_const _)).mul
    (measurable_legendreP.comp
      ((((measurable_const.add (measurable_fst.pow_const 2)).sub (measurable_snd.pow_const 2))).div
        (measurable_const.mul measurable_fst)))

/-- `P(z) ≤ √(2z)` on `[1,∞)`: the integrand is at most `(z − q)^{−1/2} = (z + q)^{1/2}`. -/
lemma legendreP_le_sqrt {z : ℝ} (hz : 1 ≤ z) : legendreP z ≤ √(2 * z) := by
  have hz0 : 0 < z := by linarith
  set q := √(z ^ 2 - 1)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hqz : q < z := by nlinarith
  have hzq : 0 < z - q := by linarith
  have hprod : (z - q) * (z + q) = 1 := by nlinarith
  have hlow : 1 / (2 * z) ≤ z - q := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpt : ∀ θ, (z + q * cos θ) ^ (-(1 / 2 : ℝ)) ≤ (z - q) ^ (-(1 / 2 : ℝ)) := by
    intro θ
    refine Real.rpow_le_rpow_of_nonpos hzq ?_ (by norm_num)
    nlinarith [neg_one_le_cos θ]
  have hbound : (z - q) ^ (-(1 / 2 : ℝ)) ≤ √(2 * z) := by
    calc (z - q) ^ (-(1 / 2 : ℝ)) ≤ (1 / (2 * z)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by norm_num)
      _ = √(2 * z) := by
          rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
            Real.sqrt_eq_rpow]
  have hint := intervalIntegral.integral_mono_on pi_pos.le
    ((by fun_prop : Continuous fun θ => z + q * cos θ).rpow_const (fun θ => Or.inl (by
      nlinarith [neg_one_le_cos θ])) |>.intervalIntegrable 0 π)
    (intervalIntegrable_const (μ := volume) (c := (z - q) ^ (-(1 / 2 : ℝ))))
    (fun θ _ => hpt θ)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
  have hP : legendreP z = (1 / π) * ∫ θ in (0 : ℝ)..π, (z + q * cos θ) ^ (-(1 / 2 : ℝ)) := rfl
  rw [hP]
  calc (1 / π) * ∫ θ in (0 : ℝ)..π, (z + q * cos θ) ^ (-(1 / 2 : ℝ))
      ≤ (1 / π) * (π * (z - q) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = (z - q) ^ (-(1 / 2 : ℝ)) := by field_simp
    _ ≤ √(2 * z) := hbound

/-- Kernel bounds on the integration domain: `0 ≤ K(ρ,σ,s) ≤ 1/σ` for `0 < σ ≤ ρ`,
`|s| ≤ ρ − σ` (via `1 ≤ z ≤ ρ/σ` and `P(z) ≤ √(2z)`). -/
lemma sideK_bounds {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (hs : |s| ≤ ρ - σ) :
    0 ≤ sideK ρ σ s ∧ sideK ρ σ s ≤ 1 / σ := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hs2 : s ^ 2 ≤ (ρ - σ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hz1 : 1 ≤ sideZ ρ σ s := by
    rw [sideZ, le_div_iff₀ (by positivity)]; nlinarith
  have hzρ : sideZ ρ σ s ≤ ρ / σ := by
    rw [sideZ, div_le_div_iff₀ (by positivity) hσ]; nlinarith [sq_nonneg s]
  have hP0 := legendreP_pos hz1
  have hP1 := legendreP_le_sqrt hz1
  have hk0 : 0 < (ρ * σ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨by unfold sideK; positivity, ?_⟩
  set A := √(ρ / σ)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hsq1 : √(ρ * σ) = A * σ := by
    rw [show ρ * σ = (ρ / σ) * σ ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hσ.le]
  have hsq2 : √(2 * (ρ / σ)) = √2 * A := Real.sqrt_mul (by norm_num) _
  have hs2le : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hk : (ρ * σ) ^ (-(1 / 2 : ℝ)) = (A * σ)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, hsq1]
  unfold sideK
  rw [hk]
  calc 1 / 2 * (A * σ)⁻¹ * legendreP (sideZ ρ σ s) ≤ 1 / 2 * (A * σ)⁻¹ * (√2 * A) := by
        gcongr
        calc legendreP (sideZ ρ σ s) ≤ √(2 * sideZ ρ σ s) := hP1
          _ ≤ √(2 * (ρ / σ)) := Real.sqrt_le_sqrt (by linarith)
          _ = √2 * A := hsq2
    _ = √2 / 2 * (1 / σ) := by field_simp
    _ ≤ 1 * (1 / σ) := by gcongr; linarith
    _ = 1 / σ := one_mul _

section Global

variable {f f' : ℝ × ℝ → ℝ} {ρ : ℝ}

lemma abs_sideW_le {M : ℝ} (hM : ∀ p, |f p| ≤ M) {σ t : ℝ} (hσ : 0 < σ)
    (hσρ : σ ≤ ρ) : |sideW f ρ σ t| ≤ (1 / σ * M) * (2 * (ρ - σ)) := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(ρ - σ)) (b := ρ - σ)
    (C := 1 / σ * M) (f := fun s => sideK ρ σ s * f (σ, t - s)) (fun s hs => by
      rw [uIoc_of_le (by linarith)] at hs
      have hs' : |s| ≤ ρ - σ := abs_le.2 ⟨hs.1.le, hs.2⟩
      obtain ⟨h0, h1⟩ := sideK_bounds hσ hσρ hs'
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_mul h1 (hM _) (abs_nonneg _) (by positivity))
  rw [Real.norm_eq_abs, show ρ - σ - -(ρ - σ) = 2 * (ρ - σ) by ring,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 * (ρ - σ) by linarith)] at hb
  unfold sideW; exact hb

lemma abs_mul_sideW_le {M : ℝ} (hM : ∀ p, |f p| ≤ M) {σ t : ℝ}
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) : |σ * sideW f ρ σ t| ≤ 2 * ρ * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rw [abs_mul, abs_of_pos hσ]
  calc σ * |sideW f ρ σ t| ≤ σ * ((1 / σ * M) * (2 * (ρ - σ))) :=
        mul_le_mul_of_nonneg_left (abs_sideW_le hM hσ hσρ) hσ.le
    _ = 2 * (ρ - σ) * M := by field_simp
    _ ≤ 2 * ρ * M := by gcongr; linarith

lemma aestronglyMeasurable_sideW (hfc : Continuous f) (t : ℝ) :
    AEStronglyMeasurable (fun σ => σ * sideW f ρ σ t) (volume.restrict (Ioc 0 ρ)) := by
  set Φ : ℝ × ℝ → ℝ := Set.indicator {q : ℝ × ℝ | -(ρ - q.1) < q.2 ∧ q.2 ≤ ρ - q.1}
    (fun q => sideK ρ q.1 q.2 * f (q.1, t - q.2)) with hΦ
  have hmeasS : MeasurableSet {q : ℝ × ℝ | -(ρ - q.1) < q.2 ∧ q.2 ≤ ρ - q.1} :=
    (measurableSet_lt (measurable_const.sub measurable_fst).neg measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
  have hΦm : StronglyMeasurable Φ := by
    refine (Measurable.indicator ?_ hmeasS).stronglyMeasurable
    exact (measurable_sideK ρ).mul (hfc.measurable.comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd)))
  have hint := hΦm.integral_prod_right' (ν := volume)
  refine (aestronglyMeasurable_id.mul hint.aestronglyMeasurable).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
  show σ * ∫ y, Φ (σ, y) = σ * sideW f ρ σ t
  congr 1
  rw [sideW, intervalIntegral.integral_of_le (by linarith [hσ.2]),
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  exact integral_congr_ae (Eventually.of_forall fun s => rfl)

variable (hfc : Continuous f) (hf'c : Continuous f')
  (hf : ∀ σ τ, HasDerivAt (fun τ => f (σ, τ)) (f' (σ, τ)) τ)
include hfc hf'c hf

lemma hasDerivAt_sideW {M' : ℝ} (hM' : ∀ p, |f' p| ≤ M') {σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (t₀ : ℝ) : HasDerivAt (fun t => sideW f ρ σ t) (sideW f' ρ σ t₀) t₀ := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ s ∈ Set.uIoc (-(ρ - σ)) (ρ - σ), |sideK ρ σ s| ≤ M := by
    refine ⟨1 / σ, fun s hs => ?_⟩
    rw [uIoc_of_le (by linarith)] at hs
    obtain ⟨h0, h1⟩ := sideK_bounds hσ hσρ (abs_le.2 ⟨hs.1.le, hs.2⟩)
    rwa [abs_of_nonneg h0]
  have hKm : Measurable fun s => sideK ρ σ s :=
    (measurable_sideK ρ).comp (measurable_const.prodMk measurable_id)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -(ρ - σ)) (b := ρ - σ) (x₀ := t₀)
    (F := fun t s => sideK ρ σ s * f (σ, t - s))
    (F' := fun t s => sideK ρ σ s * f' (σ, t - s))
    (bound := fun _ => M * M') (s := univ) Filter.univ_mem
    (Eventually.of_forall fun t => (hKm.mul (hfc.measurable.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id)))).aestronglyMeasurable)
    ?_
    ((hKm.mul (hf'c.measurable.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id)))).aestronglyMeasurable)
    (Eventually.of_forall fun s hs t _ => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hM s hs) (hM' _) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hM s hs)))
    intervalIntegrable_const
    (Eventually.of_forall fun s _ t _ => by
      have := ((hf σ (t - s)).comp t ((hasDerivAt_id t).sub_const s)).const_mul (sideK ρ σ s)
      refine this.congr_deriv ?_
      simp)
  · exact key.2
  · obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := t₀ - (ρ - σ)) (b := t₀ + (ρ - σ))).exists_bound_of_continuousOn
      ((hfc.comp (continuous_const.prodMk continuous_id :
        Continuous fun x : ℝ => (σ, x))).continuousOn)
    refine (intervalIntegrable_const (c := M * Mf)).mono_fun'
      ((hKm.mul (hfc.measurable.comp
        (measurable_const.prodMk (measurable_const.sub measurable_id)))).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun s hs => ?_)
    have hs' := hs
    rw [uIoc_of_le (by linarith)] at hs'
    show ‖sideK ρ σ s * f (σ, t₀ - s)‖ ≤ M * Mf
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (hM s hs) ?_ (abs_nonneg _) (le_trans (abs_nonneg _) (hM s hs))
    have := hMf (t₀ - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    simpa [Real.norm_eq_abs] using this

/-- `∂_t S[f] = S[∂_τ f]` for globally defined, bounded, continuous `f, ∂_τ f`. -/
theorem hasDerivAt_sideS_global {M M' : ℝ} (hM : ∀ p, |f p| ≤ M) (hM' : ∀ p, |f' p| ≤ M')
    (hρ : 0 ≤ ρ) (t₀ : ℝ) :
    HasDerivAt (fun t => sideS f (ρ, t)) (sideS f' (ρ, t₀)) t₀ := by
  rcases hρ.lt_or_eq with hρ | hρ
  swap
  · subst hρ
    simp only [sideS, intervalIntegral.integral_same]
    exact hasDerivAt_const _ _
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := ρ) (x₀ := t₀)
    (F := fun t σ => σ * sideW f ρ σ t)
    (F' := fun t σ => σ * sideW f' ρ σ t)
    (bound := fun _ => 2 * ρ * M') (s := univ) Filter.univ_mem
    (Eventually.of_forall fun t => by
      rw [uIoc_of_le hρ.le]; exact aestronglyMeasurable_sideW hfc t)
    ?_
    (by rw [uIoc_of_le hρ.le]; exact aestronglyMeasurable_sideW hf'c t₀)
    (by
      rw [uIoc_of_le hρ.le]
      exact Eventually.of_forall fun σ hσ t _ => by
        rw [Real.norm_eq_abs]; exact abs_mul_sideW_le hM' hσ.1 hσ.2)
    intervalIntegrable_const
    (by
      rw [uIoc_of_le hρ.le]
      exact Eventually.of_forall fun σ hσ t _ =>
        (hasDerivAt_sideW hfc hf'c hf hM' hσ.1 hσ.2 t).const_mul σ)
  · exact key.2
  · refine (intervalIntegrable_const (c := 2 * ρ * M)).mono_fun'
      (by rw [uIoc_of_le hρ.le]; exact aestronglyMeasurable_sideW hfc t₀) ?_
    rw [uIoc_of_le hρ.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
    show ‖σ * sideW f ρ σ t₀‖ ≤ 2 * ρ * M
    rw [Real.norm_eq_abs]; exact abs_mul_sideW_le hM hσ.1 hσ.2

end Global

end CriticalCollapse.Abel
