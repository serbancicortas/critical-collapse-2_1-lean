module

public import CriticalCollapse.Proofs.SideS.KernelBounds
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Kernel estimates for GT-CT-S3a

Source:.
We use the existing sideways operator and the smooth kernel extension from GT-CT-K.
-/

@[expose] public section

namespace CriticalCollapse.SideS2

open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS

/-- Graph node GT-CT-S3a (L.241): `0 ≤ z_ρ ≤ 1/σ` on the integration region. -/
lemma sideZr_bounds {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ - σ) : 0 ≤ sZr σ ρ s ∧ sZr σ ρ s ≤ 1 / σ := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hsq : s ^ 2 ≤ (ρ - σ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  unfold sZr
  constructor
  · apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg s]
  · rw [div_le_div_iff₀ (by positivity) hσ]
    nlinarith

/-- Graph node GT-CT-S3a (L.237): the smooth `P` extension has nonpositive derivative
and derivative absolute value at most `1/8` on `z ≥ 1`. -/
lemma legendrePExt_deriv_bounds {z : ℝ} (hz : 1 ≤ z) :
    deriv legendrePExt z ≤ 0 ∧ |deriv legendrePExt z| ≤ 1 / 8 := by
  rw [← derivWithin_legendreP hz]
  exact ⟨derivWithin_legendreP_nonpos hz,
    (abs_derivWithin_legendreP_le hz).trans (gtCtP3_legendreBounds z hz).2.2.2.2⟩

/-- Graph node GT-CT-S3a (L.240): the explicit radial kernel derivative is
`−K/(2ρ) + κ P′(z) z_ρ`. -/
lemma gR_eq {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ - σ) :
    gR σ (ρ, s) = -sideK ρ σ s / (2 * ρ) +
      sideKappa ρ σ * deriv legendrePExt (sideZ ρ σ s) * sZr σ ρ s := by
  have hz := one_le_sideZ hσ (show (ρ, s) ∈ sideRegion σ from ⟨hσρ, hs⟩)
  rw [sideK, legendreP_eq_ext hz]
  unfold gR sM sideKappa
  ring

/-- Graph node GT-CT-S3a (L.241): pointwise radial derivative bound for the kernel. -/
lemma abs_gR_le {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ - σ) :
    |gR σ (ρ, s)| ≤ sideKappa ρ σ * (1 / (2 * ρ) + 1 / (8 * σ)) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hz := one_le_sideZ hσ (show (ρ, s) ∈ sideRegion σ from ⟨hσρ, hs⟩)
  have hk := sideK_le_kappa hσ hσρ hs
  have hκ : 0 ≤ sideKappa ρ σ := hk.1.trans hk.2
  have hd := (legendrePExt_deriv_bounds hz).2
  have hzr := sideZr_bounds hσ hσρ hs
  rw [gR_eq hσ hσρ hs]
  calc
    |-sideK ρ σ s / (2 * ρ) +
        sideKappa ρ σ * deriv legendrePExt (sideZ ρ σ s) * sZr σ ρ s|
      ≤ |-sideK ρ σ s / (2 * ρ)| +
        |sideKappa ρ σ * deriv legendrePExt (sideZ ρ σ s) * sZr σ ρ s| := abs_add_le _ _
    _ = sideK ρ σ s / (2 * ρ) +
        sideKappa ρ σ * |deriv legendrePExt (sideZ ρ σ s)| * sZr σ ρ s := by
      rw [abs_div, abs_neg, abs_of_nonneg hk.1, abs_of_pos (by positivity : 0 < 2 * ρ),
        abs_mul, abs_mul, abs_of_nonneg hκ, abs_of_nonneg hzr.1]
    _ ≤ sideKappa ρ σ / (2 * ρ) + sideKappa ρ σ * (1 / 8) * (1 / σ) := by
      gcongr <;> first | exact hk.2 | exact hzr.1 | exact hzr.2
    _ = sideKappa ρ σ * (1 / (2 * ρ) + 1 / (8 * σ)) := by ring

/-- Graph node GT-CT-S3a (L.244): the radial kernel derivative is continuous
on every closed inner integration interval with positive radii. -/
lemma continuousOn_gR {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    ContinuousOn (fun s => gR σ (ρ, s)) (Icc (-(ρ - σ)) (ρ - σ)) := by
  intro s hs
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hz := one_le_sideZ hσ (show (ρ, s) ∈ sideRegion σ from
    ⟨hσρ, abs_le.2 hs⟩)
  have hZ := (hasDerivAt_sideZ_s (s := s) hσ hρ).continuousAt
  have hE := (analyticOnNhd_legendrePExt _ (one_le_mem_Ioi hz)).continuousAt.comp hZ
  have hE' := (analyticOnNhd_legendrePExt.deriv _ (one_le_mem_Ioi hz)).continuousAt.comp hZ
  have hzr : ContinuousAt (fun s => sZr σ ρ s) s := by unfold sZr; fun_prop
  exact ((continuousAt_const.mul hE).add
    (continuousAt_const.mul (hE'.mul hzr))).const_mul (1 / 2 : ℝ) |>.continuousWithinAt

/-- Graph node GT-CT-S3a (L.244): the time kernel derivative is continuous
on every closed inner integration interval with positive radii. -/
lemma continuousOn_gS {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    ContinuousOn (fun s => gS σ (ρ, s)) (Icc (-(ρ - σ)) (ρ - σ)) := by
  intro s hs
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hz := one_le_sideZ hσ (show (ρ, s) ∈ sideRegion σ from
    ⟨hσρ, abs_le.2 hs⟩)
  have hZ := (hasDerivAt_sideZ_s (s := s) hσ hρ).continuousAt
  have hE' := (analyticOnNhd_legendrePExt.deriv _ (one_le_mem_Ioi hz)).continuousAt.comp hZ
  have hzs : ContinuousAt (fun s => sZs σ ρ s) s := by unfold sZs; fun_prop
  exact (hE'.mul hzs).const_mul ((1 / 2 : ℝ) * sM σ ρ) |>.continuousWithinAt

/-- Graph node GT-CT-S3a (L.237): the sign of `K_s` is the sign of `s`. -/
lemma gS_sign {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ - σ) :
    (s ≤ 0 → gS σ (ρ, s) ≤ 0) ∧ (0 ≤ s → 0 ≤ gS σ (ρ, s)) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hz := one_le_sideZ hσ (show (ρ, s) ∈ sideRegion σ from ⟨hσρ, hs⟩)
  have hd := (legendrePExt_deriv_bounds hz).1
  have hM : 0 ≤ (1 / 2 : ℝ) * sM σ ρ := by
    unfold sM; positivity
  unfold gS sZs
  constructor
  · intro hs0
    exact mul_nonpos_of_nonneg_of_nonpos hM
      (mul_nonpos_of_nonpos_of_nonneg hd (div_nonneg (by linarith) (by positivity)))
  · intro hs0
    exact mul_nonneg hM
      (mul_nonneg_of_nonpos_of_nonpos hd (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

/-- Graph node GT-CT-S3a (L.237): the total variation of the inner kernel
is exactly twice its characteristic value minus twice its central value. -/
lemma integral_abs_gS {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    (∫ s in -(ρ - σ)..(ρ - σ), |gS σ (ρ, s)|) =
      2 * (sideKappa ρ σ - sideK ρ σ 0) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hl : 0 ≤ ρ - σ := sub_nonneg.mpr hσρ
  have hc := continuousOn_gS hσ hσρ
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (show -(ρ - σ) ≤ ρ - σ by linarith)
  have hin := hi.mono_set (show uIcc (-(ρ - σ)) 0 ⊆ uIcc (-(ρ - σ)) (ρ - σ) by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl hl)
  have hip := hi.mono_set (show uIcc 0 (ρ - σ) ⊆ uIcc (-(ρ - σ)) (ρ - σ) by
    rw [uIcc_of_le hl, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl)
  have hn : (∫ s in -(ρ - σ)..0, |gS σ (ρ, s)|) =
      -(∫ s in -(ρ - σ)..0, gS σ (ρ, s)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    exact abs_of_nonpos ((gS_sign hσ hσρ (abs_le.2 ⟨hs.1, hs.2.trans hl⟩)).1 hs.2)
  have hp : (∫ s in 0..(ρ - σ), |gS σ (ρ, s)|) =
      ∫ s in 0..(ρ - σ), gS σ (ρ, s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hl] at hs
    exact abs_of_nonneg ((gS_sign hσ hσρ (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)).2 hs.1)
  have hd : ∀ s ∈ Icc (-(ρ - σ)) (ρ - σ),
      HasDerivAt (fun s => sideKExt σ (ρ, s)) (gS σ (ρ, s)) s := by
    intro s hs
    exact hasDerivAt_sideKExt_s hσ (sideRegion_subset_open hσ (show (ρ, s) ∈ sideRegion σ from ⟨hσρ, abs_le.2 hs⟩))
  have hfn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by
      rw [uIcc_of_le (by linarith)] at hs
      exact ⟨hs.1, hs.2.trans hl⟩)) hin
  have hfp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by
      rw [uIcc_of_le hl] at hs
      exact ⟨by linarith [hs.1], hs.2⟩)) hip
  have heq : ∀ s, |s| ≤ ρ - σ → sideKExt σ (ρ, s) = sideK ρ σ s :=
    fun s hs => (sideK_eq_ext hσ ⟨hσρ, hs⟩).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hin.abs hip.abs, hn, hp, hfn, hfp,
    heq 0 (by simpa using hl), heq (-(ρ - σ)) (by rw [abs_neg, abs_of_nonneg hl]),
    heq (ρ - σ) (by rw [abs_of_nonneg hl])]
  have hchar := (gtCtK_riemannFunction hσ).2.2 ρ hσρ
  rw [hchar.1, hchar.2.1]
  ring

/-- Graph node GT-CT-S3a (L.237): the time kernel has total variation at most `2κ`. -/
lemma integral_abs_gS_le {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    (∫ s in -(ρ - σ)..(ρ - σ), |gS σ (ρ, s)|) ≤ 2 * sideKappa ρ σ := by
  rw [integral_abs_gS hσ hσρ]
  have hk := (sideK_le_kappa hσ hσρ (s := 0) (by simpa using sub_nonneg.mpr hσρ)).1
  linarith

/-- Graph node GT-CT-S3a (L.241): the integral bound for the radial kernel derivative. -/
lemma integral_abs_gR_le {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    (∫ s in -(ρ - σ)..(ρ - σ), |gR σ (ρ, s)|) ≤
      sideKappa ρ σ * (1 + ρ / (4 * σ)) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hl : 0 ≤ ρ - σ := sub_nonneg.mpr hσρ
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hi := (continuousOn_gR hσ hσρ).abs.intervalIntegrable_of_Icc
    (μ := volume) (show -(ρ - σ) ≤ ρ - σ by linarith)
  have h := intervalIntegral.integral_mono_on (show -(ρ - σ) ≤ ρ - σ by linarith)
    hi (intervalIntegrable_const (c := sideKappa ρ σ * (1 / (2 * ρ) + 1 / (8 * σ))))
    (fun s hs => abs_gR_le hσ hσρ (abs_le.2 hs))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  calc
    _ ≤ (ρ - σ - -(ρ - σ)) * (sideKappa ρ σ * (1 / (2 * ρ) + 1 / (8 * σ))) := h
    _ = sideKappa ρ σ * ((ρ - σ) / ρ + (ρ - σ) / (4 * σ)) := by ring
    _ ≤ sideKappa ρ σ * (1 + ρ / (4 * σ)) := by
      apply mul_le_mul_of_nonneg_left _ hκ
      have ha : (ρ - σ) / ρ ≤ 1 := (div_le_one hρ).2 (by linarith)
      have hb : (ρ - σ) / (4 * σ) ≤ ρ / (4 * σ) := by gcongr; linarith
      linarith

/-- The right side of the moving-endpoint formula for `∂t W` in
. This uses continuous data without derivatives of the data. -/
noncomputable def sideWT (g : ℝ × ℝ → ℝ) (ρ σ t : ℝ) : ℝ :=
  sideKappa ρ σ * (g (σ, t + (ρ - σ)) - g (σ, t - (ρ - σ))) +
    ∫ s in -(ρ - σ)..(ρ - σ), gS σ (ρ, s) * g (σ, t - s)

/-- The right side of the moving-endpoint formula for `∂ρ W` in
. -/
noncomputable def sideWR (g : ℝ × ℝ → ℝ) (ρ σ t : ℝ) : ℝ :=
  sideKappa ρ σ * (g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ))) +
    ∫ s in -(ρ - σ)..(ρ - σ), gR σ (ρ, s) * g (σ, t - s)

/-- Graph node GT-CT-S3a (L.237–242): elementary integral domination for
continuous data multiplied by an integrable continuous kernel. -/
lemma abs_integral_mul_le {a b M : ℝ} {k f : ℝ → ℝ} (hab : a ≤ b)
    (hk : ContinuousOn k (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hM : ∀ s ∈ Icc a b, |f s| ≤ M) :
    |∫ s in a..b, k s * f s| ≤ (∫ s in a..b, |k s|) * M := by
  have hi := (hk.mul hf).intervalIntegrable_of_Icc (μ := volume) hab
  calc
    _ ≤ ∫ s in a..b, |k s * f s| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ s in a..b, |k s| * M := by
      apply intervalIntegral.integral_mono_on hab hi.abs
        ((hk.abs.mul continuousOn_const).intervalIntegrable_of_Icc hab)
      intro s hs
      simp only [Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM s hs) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_mul_const M _

/-- Graph node GT-CT-S3a (L.237–238): the inner time-derivative formula
has absolute value at most `4κ ‖g‖`. -/
lemma abs_sideWT_le {g : ℝ × ℝ → ℝ} {M ρ σ t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    |sideWT g ρ σ t| ≤ 4 * sideKappa ρ σ * M := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hM : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hgM _)
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hcont : Continuous (fun s => g (σ, t - s)) := hg.comp (by fun_prop)
  have hi := abs_integral_mul_le (show -(ρ - σ) ≤ ρ - σ by linarith)
    (continuousOn_gS hσ hσρ) hcont.continuousOn (fun s _ => hgM _)
  have hib := mul_le_mul_of_nonneg_right (integral_abs_gS_le hσ hσρ) hM
  have he : |g (σ, t + (ρ - σ)) - g (σ, t - (ρ - σ))| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hgM (σ, t + (ρ - σ)), hgM (σ, t - (ρ - σ))])
  unfold sideWT
  calc
    _ ≤ |sideKappa ρ σ * (g (σ, t + (ρ - σ)) - g (σ, t - (ρ - σ)))| +
      |∫ s in -(ρ - σ)..(ρ - σ), gS σ (ρ, s) * g (σ, t - s)| := abs_add_le _ _
    _ ≤ sideKappa ρ σ * (2 * M) + (2 * sideKappa ρ σ) * M := by
      rw [abs_mul, abs_of_nonneg hκ]
      exact add_le_add (mul_le_mul_of_nonneg_left he hκ) (hi.trans hib)
    _ = _ := by ring

/-- Graph node GT-CT-S3a (L.242): the inner radial-derivative formula
has absolute value at most `κ(3 + ρ/(4σ)) ‖g‖`. -/
lemma abs_sideWR_le {g : ℝ × ℝ → ℝ} {M ρ σ t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    |sideWR g ρ σ t| ≤ sideKappa ρ σ * (3 + ρ / (4 * σ)) * M := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hM : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hgM _)
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hcont : Continuous (fun s => g (σ, t - s)) := hg.comp (by fun_prop)
  have hi := abs_integral_mul_le (show -(ρ - σ) ≤ ρ - σ by linarith)
    (continuousOn_gR hσ hσρ) hcont.continuousOn (fun s _ => hgM _)
  have hib := mul_le_mul_of_nonneg_right (integral_abs_gR_le hσ hσρ) hM
  have he : |g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ))| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith [hgM (σ, t + (ρ - σ)), hgM (σ, t - (ρ - σ))])
  unfold sideWR
  calc
    _ ≤ |sideKappa ρ σ * (g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ)))| +
      |∫ s in -(ρ - σ)..(ρ - σ), gR σ (ρ, s) * g (σ, t - s)| := abs_add_le _ _
    _ ≤ sideKappa ρ σ * (2 * M) + (sideKappa ρ σ * (1 + ρ / (4 * σ))) * M := by
      rw [abs_mul, abs_of_nonneg hκ]
      exact add_le_add (mul_le_mul_of_nonneg_left he hκ) (hi.trans hib)
    _ = _ := by ring

/-- Graph node GT-CT-S3a (L.244): on the centre line, `S[g]` has the zero
full within-triangle differential, directly from the quadratic S1 estimate. -/
theorem hasFDerivWithinAt_sideS_center {t₀ δ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    HasFDerivWithinAt (sideS g) (0 : (ℝ × ℝ) →L[ℝ] ℝ)
      (sideTriangle t₀ δ) (0, t) := by
  have hbig : (fun p => sideS g p) =O[𝓝[sideTriangle t₀ δ] (0, t)]
      (fun p => ‖p - (0, t)‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound ((4 / 15 : ℝ) * |sideC0Norm t₀ δ g|)
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hS := gtCtS1_size hg p hp
    have hr : p.1 ≤ ‖p - (0, t)‖ := by
      have h := norm_fst_le (p - (0, t))
      simpa only [Prod.fst_sub, sub_zero, Real.norm_eq_abs, abs_of_nonneg hp.1] using h
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    calc
      |sideS g p| ≤ (4 / 15) * p.1 ^ 2 * sideC0Norm t₀ δ g := hS
      _ ≤ (4 / 15) * p.1 ^ 2 * |sideC0Norm t₀ δ g| := by
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ (4 / 15) * |sideC0Norm t₀ δ g| * ‖p - (0, t)‖ ^ 2 := by
        have hpow := pow_le_pow_left₀ hp.1 hr 2
        nlinarith [mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ (4 / 15 : ℝ) * |sideC0Norm t₀ δ g| by positivity)]
  have hsmall := (Asymptotics.isLittleO_pow_sub_sub (0, t) (m := 2) (by norm_num)).mono
    (show 𝓝[sideTriangle t₀ δ] (0, t) ≤ 𝓝 (0, t) from nhdsWithin_le_nhds)
  have h := hbig.trans_isLittleO hsmall
  apply HasFDerivWithinAt.of_isLittleO
  simpa only [sideS, Prod.fst_zero, intervalIntegral.integral_same, sub_zero,
    zero_apply] using h

/-- Graph node GT-CT-S3a (L.244): the actual frozen-style within differential
of `S[g]` vanishes on the centre, including a degenerate triangle. -/
theorem fderivWithin_sideS_center {t₀ δ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    fderivWithin ℝ (sideS g) (sideTriangle t₀ δ) (0, t) = 0 := by
  rw [fderivWithin]
  simp [hasFDerivWithinAt_sideS_center hg]

/-- Graph node GT-CT-S3a (L.235): fixed-interval differentiation with a continuous
kernel and a continuously differentiable translated primitive. The data are only continuous. -/
lemma hasDerivAt_kernel_primitive {a b : ℝ} (hab : a ≤ b)
    {k f G : ℝ → ℝ} (hk : ContinuousOn k (Icc a b)) (hf : Continuous f)
    (hG : ∀ x, HasDerivAt G (f x) x) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in a..b, k s * G (t - s))
      (∫ s in a..b, k s * f (t - s)) t := by
  let c : ℝ → ℝ := fun s => max a (min s b)
  have hcm : ∀ s, c s ∈ Icc a b := fun s =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hce : ∀ s ∈ Icc a b, c s = s := fun s hs => by
    simp only [c, min_eq_left hs.2, max_eq_right hs.1]
  have hke : Continuous (fun s => k (c s)) := hk.comp_continuous hcc hcm
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hFc : Continuous (Function.uncurry (fun t s => k (c s) * G (t - s))) :=
    (hke.comp continuous_snd).mul (hGc.comp (continuous_fst.sub continuous_snd))
  have hF'c : Continuous (Function.uncurry (fun t s => k (c s) * f (t - s))) :=
    (hke.comp continuous_snd).mul (hf.comp (continuous_fst.sub continuous_snd))
  have h := hasDerivAt_integral_of_continuousOn isOpen_univ hab hFc.continuousOn
    hF'c.continuousOn (fun x _ s => by
      convert ((hG (x - s)).comp x ((hasDerivAt_id x).sub_const s)).const_mul (k (c s)) using 1 <;> simp)
    (z₀ := t) (mem_univ t)
  have he : (fun t => ∫ s in a..b, k (c s) * G (t - s)) =
      (fun t => ∫ s in a..b, k s * G (t - s)) := by
    funext t
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    simp only [hce s hs]
  rw [he] at h
  convert h using 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab] at hs
  simp only [hce s hs]

/-- Graph node GT-CT-S3a (L.233–235): differentiating a compact kernel convolution
moves the derivative onto the kernel and contributes its endpoint values. -/
lemma hasDerivAt_kernel_convolution {a b : ℝ} (hab : a ≤ b)
    {k k' f : ℝ → ℝ} (hk' : ContinuousOn k' (Icc a b))
    (hkd : ∀ s ∈ Icc a b, HasDerivAt k (k' s) s) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in a..b, k s * f (t - s))
      (k a * f (t - a) - k b * f (t - b) + ∫ s in a..b, k' s * f (t - s)) t := by
  let G : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y
  have hG : ∀ x, HasDerivAt G (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  have hk : ContinuousOn k (Icc a b) := fun s hs => (hkd s hs).continuousAt.continuousWithinAt
  have he : (fun t => ∫ s in a..b, k s * f (t - s)) =
      (fun t => k a * G (t - a) - k b * G (t - b) + ∫ s in a..b, k' s * G (t - s)) := by
    funext t
    have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun s => k s * G (t - s))
        (k' s * G (t - s) - k s * f (t - s)) s := by
      intro s hs
      rw [uIcc_of_le hab] at hs
      exact ((hkd s hs).mul ((hG (t - s)).comp s ((hasDerivAt_const s t).sub (hasDerivAt_id s)))).congr_deriv (by simp only [Function.comp_apply, zero_sub, mul_neg, mul_one]; ring)
    have hGi : ContinuousOn (fun s => G (t - s)) (Icc a b) :=
      (hGc.comp (continuous_const.sub continuous_id)).continuousOn
    have hfi : ContinuousOn (fun s => f (t - s)) (Icc a b) :=
      (hf.comp (continuous_const.sub continuous_id)).continuousOn
    have hi₁ := (hk'.mul hGi).intervalIntegrable_of_Icc (μ := volume) hab
    have hi₂ := (hk.mul hfi).intervalIntegrable_of_Icc (μ := volume) hab
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi₁.sub hi₂)
    rw [intervalIntegral.integral_sub (show IntervalIntegrable (fun s => k' s * G (t - s)) volume a b from hi₁) (show IntervalIntegrable (fun s => k s * f (t - s)) volume a b from hi₂)] at h
    linarith
  rw [he]
  have ha := ((hG (t - a)).comp t ((hasDerivAt_id t).sub_const a)).const_mul (k a)
  have hb := ((hG (t - b)).comp t ((hasDerivAt_id t).sub_const b)).const_mul (k b)
  have hi := hasDerivAt_kernel_primitive hab hk' hf hG t
  simpa only [mul_one, Pi.add_def, Pi.sub_def, Function.comp_def, id_eq] using (ha.sub hb).add hi

/-- Graph node GT-CT-S3a (L.235): the inner time formula is the actual time
derivative for continuous data, with no differentiability assumption on `g`. -/
theorem hasDerivAt_sideW_time {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (t : ℝ) :
    HasDerivAt (fun t => sideW g ρ σ t) (sideWT g ρ σ t) t := by
  have hl : 0 ≤ ρ - σ := sub_nonneg.mpr hσρ
  have h := hasDerivAt_kernel_convolution (show -(ρ - σ) ≤ ρ - σ by linarith)
    (k := fun s => sideKExt σ (ρ, s)) (f := fun τ => g (σ, τ))
    (continuousOn_gS hσ hσρ) (fun s hs => hasDerivAt_sideKExt_s hσ
      (sideRegion_subset_open hσ (show (ρ, s) ∈ sideRegion σ from ⟨hσρ, abs_le.2 hs⟩)))
    (hg.comp (continuous_const.prodMk continuous_id)) t
  have he : (fun t => ∫ s in -(ρ - σ)..(ρ - σ), sideKExt σ (ρ, s) * g (σ, t - s)) =
      (fun t => sideW g ρ σ t) := by
    funext t
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    simp only [← sideK_eq_ext hσ (show (ρ, s) ∈ sideRegion σ from ⟨hσρ, abs_le.2 hs⟩)]
  rw [he] at h
  have hchar := (gtCtK_riemannFunction hσ).2.2 ρ hσρ
  have hleft : sideKExt σ (ρ, -(ρ - σ)) = sideKappa ρ σ := by
    rw [← sideK_eq_ext hσ (show (ρ, -(ρ - σ)) ∈ sideRegion σ from
      ⟨hσρ, by rw [abs_neg, abs_of_nonneg hl]⟩), hchar.2.1]
  have hright : sideKExt σ (ρ, ρ - σ) = sideKappa ρ σ := by
    rw [← sideK_eq_ext hσ (show (ρ, ρ - σ) ∈ sideRegion σ from
      ⟨hσρ, by rw [abs_of_nonneg hl]⟩), hchar.1]
  convert h using 1
  simp only [sideWT, sub_neg_eq_add, hleft, hright]
  ring

/-- Graph node GT-CT-S3a (L.244): measurable kernel derivatives for dominated integration. -/
lemma measurable_gS (ρ : ℝ) : Measurable (fun q : ℝ × ℝ => gS q.1 (ρ, q.2)) := by
  have hD := measurable_deriv legendrePExt
  unfold gS sM sZs sideZ
  fun_prop

/-- Graph node GT-CT-S3a (L.244): a measurable inner integral remains measurable
with the moving characteristic endpoints, after multiplication by `σ`. -/
lemma aestronglyMeasurable_weighted_inner {ρ t : ℝ} {k : ℝ × ℝ → ℝ}
    (hk : Measurable k) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    AEStronglyMeasurable
      (fun σ => σ * ∫ s in -(ρ - σ)..(ρ - σ), k (σ, s) * g (σ, t - s))
      (volume.restrict (Ioc 0 ρ)) := by
  let A : Set (ℝ × ℝ) := {q | -(ρ - q.1) < q.2 ∧ q.2 ≤ ρ - q.1}
  have hA : MeasurableSet A :=
    (measurableSet_lt (measurable_const.sub measurable_fst).neg measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
  let F : ℝ × ℝ → ℝ := A.indicator (fun q => k q * g (q.1, t - q.2))
  have hF : StronglyMeasurable F :=
    ((hk.mul (hg.measurable.comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd)))).indicator hA).stronglyMeasurable
  have hi := hF.integral_prod_right' (ν := volume)
  refine (aestronglyMeasurable_id.mul hi.aestronglyMeasurable).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
  change σ * ∫ s, F (σ, s) = _
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith [hσ.2]),
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  exact integral_congr_ae (Eventually.of_forall fun s => rfl)

/-- Graph node GT-CT-S3a (L.244): measurability of the weighted inner time derivative. -/
lemma aestronglyMeasurable_sideWT {ρ t : ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    AEStronglyMeasurable (fun σ => σ * sideWT g ρ σ t) (volume.restrict (Ioc 0 ρ)) := by
  have hκ : Measurable (fun σ => sideKappa ρ σ) := by
    unfold sideKappa
    exact measurable_const.mul ((measurable_const.mul measurable_id).pow_const _)
  have he : Measurable (fun σ => σ * (sideKappa ρ σ *
      (g (σ, t + (ρ - σ)) - g (σ, t - (ρ - σ))))) := by
    exact measurable_id.mul (hκ.mul
      ((hg.measurable.comp (by fun_prop)).sub (hg.measurable.comp (by fun_prop))))
  have hi := aestronglyMeasurable_weighted_inner (ρ := ρ) (t := t) (measurable_gS ρ) hg
  simpa only [sideWT, mul_add, Pi.add_def] using he.aestronglyMeasurable.add hi

/-- Graph node GT-CT-S3a (L.238): the weighted inner time derivative is bounded
by `2 √(σ/ρ) ‖g‖`. -/
lemma abs_mul_sideWT_le {g : ℝ × ℝ → ℝ} {M ρ σ t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    |σ * sideWT g ρ σ t| ≤ 2 * Real.sqrt (σ / ρ) * M := by
  rw [abs_mul, abs_of_pos hσ]
  calc
    _ ≤ σ * (4 * sideKappa ρ σ * M) :=
      mul_le_mul_of_nonneg_left (abs_sideWT_le hg hgM hσ hσρ) hσ.le
    _ = 2 * (2 * σ * sideKappa ρ σ) * M := by ring
    _ = _ := by rw [two_mul_sigma_sideKappa (lt_of_lt_of_le hσ hσρ) hσ]

/-- Graph node GT-CT-S3a (L.238): evaluation of the elementary time-derivative majorant. -/
lemma sqrtRatioIntegral {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ σ in (0 : ℝ)..ρ, Real.sqrt (σ / ρ)) = (2 / 3) * ρ := by
  have he : (∫ σ in (0 : ℝ)..ρ, Real.sqrt (σ / ρ)) =
      (∫ σ in (0 : ℝ)..ρ, Real.sqrt σ) / Real.sqrt ρ := by
    rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le hρ.le] at hσ
    exact Real.sqrt_div hσ.1 ρ
  rw [he, sqrtIntegral]
  have hpow : ρ ^ (3 / 2 : ℝ) = Real.sqrt ρ * ρ := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hρ,
      ← Real.sqrt_eq_rpow, Real.rpow_one]
  rw [hpow]
  field_simp

/-- The outer time derivative formula in. -/
noncomputable def sideST (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..p.1, σ * sideWT g p.1 σ p.2

/-- Graph node GT-CT-S3a (L.238, L.244): the outer time differentiation formula
is valid for continuous bounded data, with an integrable uniform majorant. -/
theorem hasDerivAt_sideS_time_global {g : ℝ × ℝ → ℝ} {M ρ : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hρ : 0 ≤ ρ) (t : ℝ) :
    HasDerivAt (fun t => sideS g (ρ, t)) (sideST g (ρ, t)) t := by
  rcases hρ.eq_or_lt with hρ | hρ
  · subst ρ
    simpa only [sideS, sideST, intervalIntegral.integral_same] using hasDerivAt_const t (0 : ℝ)
  have hM : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hgM _)
  have hbound : ∀ σ ∈ Ioc 0 ρ, ∀ t, |σ * sideWT g ρ σ t| ≤ 2 * M := by
    intro σ hσ t
    apply (abs_mul_sideWT_le hg hgM hσ.1 hσ.2).trans
    have hsqrt : Real.sqrt (σ / ρ) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hρ).2 hσ.2)
    nlinarith
  have hWi : IntervalIntegrable (fun σ => σ * sideW g ρ σ t) volume 0 ρ := by
    refine (intervalIntegrable_const (c := 2 * ρ * M)).mono_fun' ?_ ?_
    · rw [uIoc_of_le hρ.le]; exact aestronglyMeasurable_sideW hg t
    · rw [uIoc_of_le hρ.le]
      exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => by
        simpa only [Real.norm_eq_abs] using abs_mul_sideW_le hgM hσ.1 hσ.2)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun t σ => σ * sideW g ρ σ t)
    (F' := fun t σ => σ * sideWT g ρ σ t) (bound := fun _ => 2 * M)
    (s := univ) (a := 0) (b := ρ) (x₀ := t) univ_mem
    (Eventually.of_forall fun t => by
      rw [uIoc_of_le hρ.le]; exact aestronglyMeasurable_sideW hg t)
    hWi
    (by rw [uIoc_of_le hρ.le]; exact aestronglyMeasurable_sideWT hg)
    (by
      rw [uIoc_of_le hρ.le]
      exact Eventually.of_forall fun σ hσ t _ => by
        simpa only [Real.norm_eq_abs] using hbound σ hσ t)
    intervalIntegrable_const
    (by
      rw [uIoc_of_le hρ.le]
      exact Eventually.of_forall fun σ hσ t _ =>
        (hasDerivAt_sideW_time hg hσ.1 hσ.2 t).const_mul σ)
  exact h.2

/-- Graph node GT-CT-S3a (L.238): the sharp `4/3` bound for the outer time
formula, for continuous bounded data. -/
theorem abs_sideST_le_global {g : ℝ × ℝ → ℝ} {M ρ t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hρ : 0 ≤ ρ) :
    |sideST g (ρ, t)| ≤ (4 / 3) * ρ * M := by
  rcases hρ.eq_or_lt with hρ | hρ
  · subst ρ; simp [sideST]
  have hM : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hgM _)
  have hi : IntervalIntegrable (fun σ => σ * sideWT g ρ σ t) volume 0 ρ := by
    refine (intervalIntegrable_const (c := 2 * M)).mono_fun' ?_ ?_
    · rw [uIoc_of_le hρ.le]; exact aestronglyMeasurable_sideWT hg
    · rw [uIoc_of_le hρ.le]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
      simp only [Real.norm_eq_abs]
      apply (abs_mul_sideWT_le hg hgM hσ.1 hσ.2).trans
      have hsqrt : Real.sqrt (σ / ρ) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hρ).2 hσ.2)
      nlinarith
  have hmajor : IntervalIntegrable (fun σ => 2 * Real.sqrt (σ / ρ) * M) volume 0 ρ :=
    (continuous_const.mul (continuous_sqrt.comp (continuous_id.div_const ρ))).mul continuous_const
      |>.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_ae_restrict hρ.le hi.abs hmajor (by
    exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun σ hσ => by
      rcases eq_or_lt_of_le hσ.1 with hs | hs
      · subst σ; simp
      · exact abs_mul_sideWT_le hg hgM hs hσ.2))
  calc
    _ ≤ ∫ σ in (0 : ℝ)..ρ, |σ * sideWT g ρ σ t| :=
      intervalIntegral.abs_integral_le_integral_abs hρ.le
    _ ≤ ∫ σ in (0 : ℝ)..ρ, 2 * Real.sqrt (σ / ρ) * M := hmono
    _ = (4 / 3) * ρ * M := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, sqrtRatioIntegral hρ]
      ring

/-- Graph node GT-CT-S3a (L.235): the inner time formula only uses data
in the sideways past of the output point. -/
lemma sideWT_congr {t₀ δ ρ σ t : ℝ} {g h : ℝ × ℝ → ℝ}
    (he : EqOn g h (sideTriangle t₀ δ)) (hp : (ρ, t) ∈ sideTriangle t₀ δ)
    (hσ : σ ∈ Icc 0 ρ) : sideWT g ρ σ t = sideWT h ρ σ t := by
  have hl : 0 ≤ ρ - σ := sub_nonneg.mpr hσ.2
  have hm : (σ, t - (ρ - σ)) ∈ sideTriangle t₀ δ :=
    sideTriangle_cone hp hσ (by rw [abs_of_nonneg hl])
  have hp' : (σ, t + (ρ - σ)) ∈ sideTriangle t₀ δ := by
    simpa only [sub_neg_eq_add] using sideTriangle_cone hp hσ
      (s := -(ρ - σ)) (by rw [abs_neg, abs_of_nonneg hl])
  unfold sideWT
  rw [he hm, he hp']
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  simp only [he (sideTriangle_cone hp hσ (abs_le.2 hs))]

/-- Graph node GT-CT-S3a (L.238): the outer time formula is local to the triangle. -/
lemma sideST_congr {t₀ δ : ℝ} {g h : ℝ × ℝ → ℝ}
    (he : EqOn g h (sideTriangle t₀ δ)) {p : ℝ × ℝ}
    (hp : p ∈ sideTriangle t₀ δ) : sideST g p = sideST h p := by
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hp.1] at hσ
  simp only [sideWT_congr he hp hσ]

/-- Graph node GT-CT-S3a, time clause:
continuous triangle data have the stated within-slice time derivative and its sharp bound. -/
theorem gtCtS3a_time {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    ∀ p ∈ sideTriangle t₀ δ,
      HasDerivWithinAt (fun t => sideS g (p.1, t)) (sideST g p)
        {t | (p.1, t) ∈ sideTriangle t₀ δ} p.2 ∧
      |sideST g p| ≤ (4 / 3) * p.1 * sideC0Norm t₀ δ g := by
  intro p hp
  have hδ : 0 ≤ δ := by linarith [hp.1, hp.2.1]
  let ge : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hge : Continuous ge :=
    hg.comp_continuous (continuous_sideProject t₀ δ) (fun q => sideProject_mem hδ q)
  have hgeM : ∀ q, |ge q| ≤ sideC0Norm t₀ δ g :=
    fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)
  have he : EqOn ge g (sideTriangle t₀ δ) := fun q hq => by
    simp only [ge, sideProject_eq_self hq]
  have hd := (hasDerivAt_sideS_time_global hge hgeM hp.1 p.2).hasDerivWithinAt
    (s := {t | (p.1, t) ∈ sideTriangle t₀ δ})
  have hb := abs_sideST_le_global (t := p.2) hge hgeM hp.1
  rw [sideST_congr he hp] at hd hb
  exact ⟨hd.congr (fun t ht => (sideS_congr he ht).symm) (sideS_congr he hp).symm, hb⟩

/-- Graph node GT-CT-S3a (L.240): globally continuous parameter derivatives
can be integrated over either orientation of a fixed interval. -/
lemma hasDerivAt_fixedIntegral {F F' : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hc' : Continuous (Function.uncurry F'))
    (hd : ∀ x s, HasDerivAt (fun x => F x s) (F' x s) x) (a b x : ℝ) :
    HasDerivAt (fun x => ∫ s in a..b, F x s) (∫ s in a..b, F' x s) x := by
  rcases le_total a b with hab | hab
  · exact hasDerivAt_integral_of_continuousOn isOpen_univ hab hc.continuousOn
      hc'.continuousOn (fun x _ s => hd x s) (mem_univ x)
  · have h := hasDerivAt_integral_of_continuousOn isOpen_univ hab hc.continuousOn
      hc'.continuousOn (fun x _ s => hd x s) (mem_univ x)
    simpa only [← intervalIntegral.integral_symm, Pi.neg_def] using h.neg

/-- Graph node GT-CT-S3a (L.240): a parametric primitive has the full
differential assembled from the parameter derivative and FTC endpoint derivative. -/
lemma hasFDerivAt_parametricPrimitive {F F' : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hc' : Continuous (Function.uncurry F'))
    (hd : ∀ x s, HasDerivAt (fun x => F x s) (F' x s) x) (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ∫ s in c..p.2, F p.1 s)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (∫ s in c..p.2, F' p.1 s)).coprod
        ((1 : ℝ →L[ℝ] ℝ).smulRight (F p.1 p.2))) p := by
  have hI : Continuous (fun p : ℝ × ℝ => ∫ s in c..p.2, F' p.1 s) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hc'
  have h₁ : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
      HasFDerivAt (fun x => ∫ s in c..q.2, F x s)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∫ s in c..q.2, F' q.1 s)) q.1 :=
    Eventually.of_forall fun q => (hasDerivAt_fixedIntegral hc hc' hd c q.2 q.1).hasFDerivAt
  have h₂ : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
      HasFDerivAt (fun y => ∫ s in c..y, F q.1 s)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (F q.1 q.2)) q.2 := by
    refine Eventually.of_forall fun q => ?_
    have hsec : Continuous (F q.1) := hc.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_hasDerivAt_right (hsec.intervalIntegrable _ _)
      hsec.stronglyMeasurable.stronglyMeasurableAtFilter hsec.continuousAt).hasFDerivAt
  have hc₁ : ContinuousAt (fun q : ℝ × ℝ =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (∫ s in c..q.2, F' q.1 s)) p := by
    rw [continuousAt_clm_apply]
    intro z
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul] using
      hI.continuousAt.const_mul z
  have hc₂ : ContinuousAt (fun q : ℝ × ℝ =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (F q.1 q.2)) p := by
    rw [continuousAt_clm_apply]
    intro z
    simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, Function.uncurry] using
      hc.continuousAt.const_mul z
  exact (hasStrictFDerivAt_uncurry_coprod
    (f := fun x y => ∫ s in c..y, F x s)
    (f₁ := fun x y => (1 : ℝ →L[ℝ] ℝ).smulRight (∫ s in c..y, F' x s))
    (f₂ := fun x y => (1 : ℝ →L[ℝ] ℝ).smulRight (F x y))
    (u := p) h₁ h₂ hc₁ hc₂).hasFDerivAt

/-- Graph node GT-CT-S3a (L.233–240): Leibniz differentiation for continuous
integrands with moving endpoints and a continuous parameter derivative. -/
lemma hasDerivAt_movingIntegral {F F' : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hc' : Continuous (Function.uncurry F'))
    (hd : ∀ x s, HasDerivAt (fun x => F x s) (F' x s) x)
    {a b : ℝ → ℝ} {a' b' x : ℝ} (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun x => ∫ s in a x..b x, F x s)
      ((∫ s in a x..b x, F' x s) + F x (b x) * b' - F x (a x) * a') x := by
  have hA := (hasFDerivAt_parametricPrimitive hc hc' hd 0 (x, a x)).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk ha)
  have hB := (hasFDerivAt_parametricPrimitive hc hc' hd 0 (x, b x)).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk hb)
  have he : (fun x => (∫ s in (0 : ℝ)..b x, F x s) - ∫ s in (0 : ℝ)..a x, F x s) =
      (fun x => ∫ s in a x..b x, F x s) := by
    funext x
    have hsec : Continuous (F x) := hc.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_interval_sub_left (hsec.intervalIntegrable _ _) (hsec.intervalIntegrable _ _)
  have h := hB.sub hA
  simp only [Function.comp_def, Pi.sub_def, id_eq] at h
  rw [he] at h
  convert h using 1
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]
  have hsec : Continuous (F' x) := hc'.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_interval_sub_left (hsec.intervalIntegrable 0 (b x))
    (hsec.intervalIntegrable 0 (a x))]
  ring

/-- A C¹ extension of `P` below `1`, used solely to justify the moving-endpoint
calculus in. It agrees with the landed analytic extension on `[1,∞)`. -/
noncomputable def sideP1Ext (z : ℝ) : ℝ :=
  legendrePExt (max 1 z) + deriv legendrePExt (max 1 z) * arctan (z - max 1 z)

/-- The derivative of the C¹ extension used in the calculus of source L.240. -/
noncomputable def sideP1ExtD (z : ℝ) : ℝ :=
  deriv legendrePExt (max 1 z) * (1 / (1 + (z - max 1 z) ^ 2))

/-- Graph node GT-CT-S3a (L.240): the auxiliary extension agrees with `P` and `P′` above `1`. -/
lemma sideP1Ext_eq {z : ℝ} (hz : 1 ≤ z) :
    sideP1Ext z = legendrePExt z ∧ sideP1ExtD z = deriv legendrePExt z := by
  simp [sideP1Ext, sideP1ExtD, max_eq_right hz]

/-- Graph node GT-CT-S3a (L.240): both the auxiliary extension and its derivative are continuous. -/
lemma continuous_sideP1Ext : Continuous sideP1Ext ∧ Continuous sideP1ExtD := by
  have hE : Continuous (fun z => legendrePExt (max 1 z)) :=
    (show ContinuousOn legendrePExt (Ici 1) from fun z hz =>
      (analyticOnNhd_legendrePExt z (one_le_mem_Ioi hz)).continuousAt.continuousWithinAt).comp_continuous
      (continuous_const.max continuous_id) (fun z => le_max_left _ _)
  have hD : Continuous (fun z => deriv legendrePExt (max 1 z)) :=
    (show ContinuousOn (deriv legendrePExt) (Ici 1) from fun z hz =>
      (analyticOnNhd_legendrePExt.deriv z (one_le_mem_Ioi hz)).continuousAt.continuousWithinAt).comp_continuous
      (continuous_const.max continuous_id) (fun z => le_max_left _ _)
  constructor
  · exact hE.add (hD.mul (continuous_arctan.comp (continuous_id.sub (continuous_const.max continuous_id))))
  · exact hD.mul (continuous_const.div
      (continuous_const.add ((continuous_id.sub (continuous_const.max continuous_id)).pow 2))
      (fun z => by positivity))

/-- Graph node GT-CT-S3a (L.240): the auxiliary extension has its stated derivative everywhere. -/
lemma hasDerivAt_sideP1Ext (z : ℝ) : HasDerivAt sideP1Ext (sideP1ExtD z) z := by
  have hleft : ∀ x ≤ 1, sideP1Ext x = legendrePExt 1 + deriv legendrePExt 1 * arctan (x - 1) :=
    fun x hx => by simp only [sideP1Ext, max_eq_left hx]
  rcases lt_trichotomy z 1 with hz | rfl | hz
  · simpa only [sideP1ExtD, max_eq_left hz.le] using
      (hasDerivAt_lin legendrePExt (deriv legendrePExt) 1 z).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hz) fun x hx => hleft x hx.le)
  · have h₁ : HasDerivWithinAt sideP1Ext (deriv legendrePExt 1) (Iic 1) 1 := by
      have h := (hasDerivAt_lin legendrePExt (deriv legendrePExt) 1 1).hasDerivWithinAt (s := Iic 1)
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, div_one, mul_one] at h
      exact h.congr (fun x hx => hleft x hx) (hleft 1 le_rfl)
    have h₂ : HasDerivWithinAt sideP1Ext (deriv legendrePExt 1) (Ici 1) 1 :=
      (hasDerivAt_E (one_le_mem_Ioi (le_refl (1 : ℝ)))).hasDerivWithinAt.congr
        (fun x hx => (sideP1Ext_eq hx).1) (sideP1Ext_eq le_rfl).1
    have h := h₁.union h₂
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    simpa only [(sideP1Ext_eq (le_refl (1 : ℝ))).2] using h
  · rw [(sideP1Ext_eq hz.le).2]
    exact (hasDerivAt_E (one_le_mem_Ioi hz.le)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hz) fun x hx => (sideP1Ext_eq hx.le).1)

/-- The C¹ kernel extension for the moving-endpoint step of source L.240. -/
noncomputable def sideK1 (ρ σ s : ℝ) : ℝ := sideKappa ρ σ * sideP1Ext (sideZ ρ σ s)

/-- The radial derivative of the extended kernel used in source L.240. -/
noncomputable def sideK1R (ρ σ s : ℝ) : ℝ :=
  -sideK1 ρ σ s / (2 * ρ) + sideKappa ρ σ * sideP1ExtD (sideZ ρ σ s) * sZr σ ρ s

/-- Graph node GT-CT-S3a (L.240): differentiation of the extended kernel in the radial variable. -/
lemma hasDerivAt_sideK1_r {ρ σ s : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    HasDerivAt (fun r => sideK1 r σ s) (sideK1R ρ σ s) ρ := by
  have hκ := (hasDerivAt_sM hσ hρ).const_mul (1 / 2 : ℝ)
  have hP := (hasDerivAt_sideP1Ext (sideZ ρ σ s)).comp ρ (hasDerivAt_sideZ_r hσ hρ)
  exact (hκ.mul hP).congr_deriv (by unfold sideK1R sideK1 sideKappa sM; dsimp; ring)

/-- Graph node GT-CT-S3a (L.240): agreement of the extended kernel and its radial derivative
with the original kernel and the landed explicit derivative on the integration region. -/
lemma sideK1_eq {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ - σ) : sideK1 ρ σ s = sideK ρ σ s ∧ sideK1R ρ σ s = gR σ (ρ, s) := by
  have hz := one_le_sideZ hσ (show (ρ, s) ∈ sideRegion σ from ⟨hσρ, hs⟩)
  have he := sideP1Ext_eq hz
  constructor
  · unfold sideK1 sideK sideKappa
    rw [he.1, legendreP_eq_ext hz]
  · rw [sideK1R, sideK1, he.1, he.2, gR_eq hσ hσρ hs]
    rw [sideK, legendreP_eq_ext hz]
    rfl

/-- Graph node GT-CT-S3a (L.240): the reflected integration variable converts
`τ`-integrals to the original `s`-integrals. -/
lemma integral_sideReflect (k f : ℝ → ℝ) (l t : ℝ) :
    (∫ τ in t - l..t + l, k (t - τ) * f τ) = ∫ s in -l..l, k s * f (t - s) := by
  have h := intervalIntegral.integral_comp_sub_left (fun s => k s * f (t - s)) t
    (a := t - l) (b := t + l)
  simpa only [sub_sub_cancel, show t - (t + l) = -l by ring] using h

/-- The inner integral using the C¹ kernel extension, for the moving-endpoint
proof at. -/
noncomputable def sideW1 (g : ℝ × ℝ → ℝ) (ρ σ t : ℝ) : ℝ :=
  ∫ s in -(ρ - σ)..(ρ - σ), sideK1 ρ σ s * g (σ, t - s)

/-- Graph node GT-CT-S3a (L.240): the auxiliary inner integral agrees with `W`
on both sides of `ρ = σ`, because `z ≥ 1` throughout the possibly reversed interval. -/
lemma sideW1_eq {ρ σ t : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (g : ℝ × ℝ → ℝ) :
    sideW1 g ρ σ t = sideW g ρ σ t := by
  apply intervalIntegral.integral_congr
  intro s hs
  have hs2 : s ^ 2 ≤ (ρ - σ) ^ 2 := by
    rcases le_total σ ρ with h | h
    · rw [uIcc_of_le (by linarith)] at hs
      nlinarith [mul_nonneg (show 0 ≤ s + (ρ - σ) by linarith [hs.1])
        (show 0 ≤ (ρ - σ) - s by linarith [hs.2])]
    · rw [uIcc_of_ge (by linarith)] at hs
      nlinarith [mul_nonneg (show 0 ≤ s - (ρ - σ) by linarith [hs.1])
        (show 0 ≤ -(ρ - σ) - s by linarith [hs.2])]
  have hz : 1 ≤ sideZ ρ σ s := by
    rw [sideZ, le_div_iff₀ (by positivity)]
    nlinarith
  simp only [sideK1, (sideP1Ext_eq hz).1, sideK, sideKappa, legendreP_eq_ext hz]

/-- Graph node GT-CT-S3a (L.240): values of the C¹ kernel extension on either characteristic. -/
lemma sideK1_char {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    sideK1 ρ σ (ρ - σ) = sideKappa ρ σ ∧
    sideK1 ρ σ (-(ρ - σ)) = sideKappa ρ σ := by
  have hP : sideP1Ext 1 = 1 := by
    rw [(sideP1Ext_eq (le_refl (1 : ℝ))).1, ← legendreP_eq_ext le_rfl, legendreP_one]
  constructor
  · rw [sideK1, sideZ_char hρ.ne' hσ.ne' rfl, hP, mul_one]
  · rw [sideK1, sideZ_char hρ.ne' hσ.ne' (by ring), hP, mul_one]

/-- Graph node GT-CT-S3a (L.240): joint continuity of the reparametrized extended
kernel and its radial derivative, allowing continuous data in the integration variable. -/
lemma continuous_sideK1_exp (σ t : ℝ) (hσ : 0 < σ) :
    Continuous (fun p : ℝ × ℝ => sideK1 (exp p.1) σ (t - p.2)) ∧
    Continuous (fun p : ℝ × ℝ => sideK1R (exp p.1) σ (t - p.2)) := by
  have he : Continuous (fun p : ℝ × ℝ => exp p.1) := continuous_exp.comp continuous_fst
  have hz : Continuous (fun p : ℝ × ℝ => sideZ (exp p.1) σ (t - p.2)) := by
    unfold sideZ
    exact ((he.pow 2).add continuous_const |>.sub ((continuous_const.sub continuous_snd).pow 2)).div
      ((continuous_const.mul he).mul continuous_const) (fun p => by positivity)
  have hm : Continuous (fun p : ℝ × ℝ => sideKappa (exp p.1) σ) := by
    unfold sideKappa
    exact continuous_const.mul ((he.mul continuous_const).rpow_const (fun p => Or.inl (by
      change exp p.1 * σ ≠ 0
      exact mul_ne_zero (exp_ne_zero _) hσ.ne')))
  have hK : Continuous (fun p : ℝ × ℝ => sideK1 (exp p.1) σ (t - p.2)) :=
    hm.mul (continuous_sideP1Ext.1.comp hz)
  refine ⟨hK, ?_⟩
  unfold sideK1R
  refine (hK.neg.div (show Continuous (fun p : ℝ × ℝ => 2 * exp p.1) from continuous_const.mul he)
    (fun p => mul_ne_zero (by norm_num) (exp_ne_zero _))).add ?_
  apply (hm.mul (continuous_sideP1Ext.2.comp hz)).mul
  unfold sZr
  exact ((he.pow 2).sub continuous_const |>.add ((continuous_const.sub continuous_snd).pow 2)).div
    ((continuous_const.mul (he.pow 2)).mul continuous_const) (fun p => by positivity)

/-- Graph node GT-CT-S3a (L.240): the radial moving-endpoint formula for the
auxiliary kernel, proved with an exponential parameter so the radius stays positive. -/
lemma hasDerivAt_sideW1_radial {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun r => sideW1 g r σ t)
      (sideKappa ρ σ * (g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ))) +
        ∫ s in -(ρ - σ)..(ρ - σ), sideK1R ρ σ s * g (σ, t - s)) ρ := by
  let F : ℝ → ℝ → ℝ := fun x τ => sideK1 (exp x) σ (t - τ) * g (σ, τ)
  let F' : ℝ → ℝ → ℝ := fun x τ => exp x * sideK1R (exp x) σ (t - τ) * g (σ, τ)
  have hc : Continuous (Function.uncurry F) :=
    (continuous_sideK1_exp σ t hσ).1.mul (hg.comp (continuous_const.prodMk continuous_snd))
  have hc' : Continuous (Function.uncurry F') :=
    ((continuous_exp.comp continuous_fst).mul (continuous_sideK1_exp σ t hσ).2).mul
      (hg.comp (continuous_const.prodMk continuous_snd))
  have hd : ∀ x τ, HasDerivAt (fun x => F x τ) (F' x τ) x := by
    intro x τ
    exact (((hasDerivAt_sideK1_r (s := t - τ) (exp_pos x) hσ).comp x (hasDerivAt_exp x)).mul_const
      (g (σ, τ))).congr_deriv (by dsimp [F']; ring)
  have ha := (hasDerivAt_const (log ρ) t).sub ((hasDerivAt_exp (log ρ)).sub_const σ)
  have hb := (hasDerivAt_const (log ρ) t).add ((hasDerivAt_exp (log ρ)).sub_const σ)
  have h := hasDerivAt_movingIntegral hc hc' hd ha hb
  simp only [F, F', Pi.sub_def, Pi.add_def, exp_log hρ, zero_sub, zero_add] at h
  have he : (fun x => ∫ τ in t - (exp x - σ)..t + (exp x - σ),
      sideK1 (exp x) σ (t - τ) * g (σ, τ)) = (fun x => sideW1 g (exp x) σ t) := by
    funext x
    exact integral_sideReflect (sideK1 (exp x) σ) (fun τ => g (σ, τ)) (exp x - σ) t
  rw [he] at h
  have hlog := h.comp ρ (hasDerivAt_log hρ.ne')
  have he' : (fun r => sideW1 g (exp (log r)) σ t) =ᶠ[𝓝 ρ] (fun r => sideW1 g r σ t) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    rw [exp_log hr]
  have hresult := hlog.congr_of_eventuallyEq he'.symm
  have hchar := sideK1_char hρ hσ
  convert hresult using 1
  rw [show t - (t + (ρ - σ)) = -(ρ - σ) by ring, sub_sub_cancel,
    hchar.1, hchar.2,
    show (fun s => ρ * sideK1R ρ σ (t - s) * g (σ, s)) =
      (fun s => ρ * (sideK1R ρ σ (t - s) * g (σ, s))) by funext s; ring,
    intervalIntegral.integral_const_mul,
    integral_sideReflect (sideK1R ρ σ) (fun τ => g (σ, τ)) (ρ - σ) t]
  field_simp
  ring

/-- Graph node GT-CT-S3a (L.240): the actual radial derivative of `W` for
continuous data, with exactly the moving-endpoint formula asserted in the source. -/
theorem hasDerivAt_sideW_radial {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {ρ σ : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (t : ℝ) :
    HasDerivAt (fun r => sideW g r σ t) (sideWR g ρ σ t) ρ := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have he : (fun r => sideW1 g r σ t) =ᶠ[𝓝 ρ] (fun r => sideW g r σ t) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact sideW1_eq hr hσ g
  have h := (hasDerivAt_sideW1_radial hg hρ hσ t).congr_of_eventuallyEq he.symm
  convert h using 1
  unfold sideWR
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  simp only [(sideK1_eq hσ hσρ (abs_le.2 hs)).2]

end CriticalCollapse.SideS2
