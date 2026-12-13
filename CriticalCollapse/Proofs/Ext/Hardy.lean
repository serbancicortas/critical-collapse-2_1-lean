module

public import Mathlib

@[expose] public section

/-!
# The one-dimensional weighted Hardy inequality (external node `EXT:hardy-inequality`)

Mathlib has no Hardy inequality. The graph consumer MG-H2 ((H2b)) uses
"Hardy with constant 1 applied to `rξ`, with `ξ(u,0) = 0`": with `g = rξ` and
`∂_r(rξ) = -r ∂_r w ∫₀^R ξ²/r` by `∫₀^R r (∂_r w)²`,
i.e. `∫₀^R g²/r³ ≤ ∫₀^R g'²/r`.

We prove the general weighted form (`hardy_weighted`): for `p > -1`, `g` continuous on `[0, R]`,
`C¹` on `(0, R]`, `g(0) = 0`, and `∫₀^R g'²/r^p < ∞`,
`∫₀^R g²/r^{p+2} ≤ (2/(p+1))² ∫₀^R g'²/r^p` (and the left side is finite). The case `p = 1`
(constant `1`) is `hardy_cube` and, in the variables of MG-H2, `hardy_MGH2`.

Proof: on `[ε, R]` integrate `(g² r^{-(p+1)})' = 2 g g' r^{-(p+1)} - (p+1) g² r^{-(p+2)}` and use
AM-GM; the boundary term at `ε` is controlled by `g(ε)² ≤ ε^{p+1}/(p+1) ∫₀^ε g'²/r^p`
(Cauchy–Schwarz on `g(ε) = ∫₀^ε g'`), which is absorbed exactly; then let `ε → 0`.
-/

namespace CriticalCollapse
namespace Ext

open Set MeasureTheory intervalIntegral Filter Topology

/-- If `|x| ≤ (s/2) a + b/(2s)` for all `s > 0`, with `b > 0`, then `x² ≤ a b`. -/
lemma sq_le_mul_of_forall_amgm {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ s > 0, |x| ≤ s / 2 * a + b / (2 * s)) : x ^ 2 ≤ a * b := by
  by_cases hx : x = 0
  · rw [hx]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  set y := |x| with hy
  have hypos : 0 < y := abs_pos.mpr hx
  have h1 := h (b / y) (by positivity)
  have e1 : b / (2 * (b / y)) = y / 2 := by field_simp
  have e2 : b / y / 2 * a = a * b / (2 * y) := by field_simp
  rw [e1, e2] at h1
  have h2 : y / 2 ≤ a * b / (2 * y) := by linarith
  rw [le_div_iff₀ (by positivity)] at h2
  have : x ^ 2 = y * y := by rw [hy, ← sq_abs, sq]
  rw [this]; nlinarith

/-- The boundary estimate (Cauchy–Schwarz on `g(ε) = ∫₀^ε g'`):
`g(ε)² ≤ (∫₀^ε g'²/r^p) · ε^{p+1}/(p+1)`. -/
lemma hardy_boundary {g g' : ℝ → ℝ} {R p ε : ℝ} (hp : -1 < p)
    (hg : ContinuousOn g (Icc 0 R)) (hg0 : g 0 = 0) (hg' : ContinuousOn g' (Ioc 0 R))
    (hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r)
    (hint : IntervalIntegrable (fun r => g' r ^ 2 / r ^ p) volume 0 R)
    (hε : 0 < ε) (hεR : ε ≤ R) :
    g ε ^ 2 ≤ (∫ r in (0 : ℝ)..ε, g' r ^ 2 / r ^ p) * (ε ^ (p + 1) / (p + 1)) := by
  have hq : 0 < p + 1 := by linarith
  have hsub : Ioc 0 ε ⊆ Ioc 0 R := Ioc_subset_Ioc_right hεR
  have hJint : IntervalIntegrable (fun r => g' r ^ 2 / r ^ p) volume 0 ε :=
    hint.mono_set (by rw [uIcc_of_le hε.le, uIcc_of_le (hε.le.trans hεR)];
                      exact Icc_subset_Icc_right hεR)
  have hPint : IntervalIntegrable (fun r : ℝ => r ^ p) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' hp
  -- pointwise AM-GM: `|g'| ≤ (s/2) g'²/r^p + r^p/(2s)` for `r > 0`, `s > 0`
  have hamgm : ∀ s > (0 : ℝ), ∀ r > (0 : ℝ),
      |g' r| ≤ s / 2 * (g' r ^ 2 / r ^ p) + 1 / (2 * s) * r ^ p := by
    intro s hs r hr
    have hP : 0 < r ^ p := Real.rpow_pos_of_pos hr p
    set P := r ^ p
    set z := |g' r|
    have hz : g' r ^ 2 = z ^ 2 := (sq_abs _).symm
    rw [hz]
    have key : s / 2 * (z ^ 2 / P) + 1 / (2 * s) * P - z = (s * z - P) ^ 2 / (2 * s * P) := by
      field_simp; ring
    have : 0 ≤ (s * z - P) ^ 2 / (2 * s * P) := by positivity
    linarith
  -- `g'` is integrable on `[0, ε]`
  have hg'int : IntervalIntegrable g' volume 0 ε := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le]
    have hdom : IntegrableOn (fun r => 1 / 2 * (g' r ^ 2 / r ^ p) + 1 / (2 * 1) * r ^ p)
        (Ioc 0 ε) := by
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp hJint
      have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp hPint
      exact (h1.const_mul _).add (h2.const_mul _)
    refine hdom.mono' ((hg'.mono hsub).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs]
    have := hamgm 1 one_pos r hr.1
    simpa using this
  have hFTC : ∫ r in (0 : ℝ)..ε, g' r = g ε := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hε.le (hg.mono (Icc_subset_Icc_right hεR))
      (fun r hr => hderiv r ⟨hr.1, hr.2.trans_le hεR⟩) hg'int, hg0, sub_zero]
  have hpow : ∫ r in (0 : ℝ)..ε, r ^ p = ε ^ (p + 1) / (p + 1) := by
    rw [integral_rpow (Or.inl hp), Real.zero_rpow hq.ne', sub_zero]
  apply sq_le_mul_of_forall_amgm (intervalIntegral.integral_nonneg hε.le
    (fun r hr => div_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.1 _)))
    (by positivity)
  intro s hs
  rw [← hFTC]
  refine (intervalIntegral.abs_integral_le_integral_abs hε.le).trans ?_
  have hmono : ∫ r in (0 : ℝ)..ε, |g' r| ≤
      ∫ r in (0 : ℝ)..ε, (s / 2 * (g' r ^ 2 / r ^ p) + 1 / (2 * s) * r ^ p) := by
    rw [intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_of_le hε.le]
    apply setIntegral_mono_on
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp hg'int).abs
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp
        ((hJint.const_mul _).add (hPint.const_mul _)))
    · exact measurableSet_Ioc
    · intro r hr; exact hamgm s hs r hr.1
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (hJint.const_mul _) (hPint.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hpow]
  field_simp

/-- The truncated Hardy estimate: for `0 < ε ≤ R`,
`∫_ε^R g²/r^{p+2} ≤ (2/(p+1))² ∫₀^R g'²/r^p`. -/
lemma hardy_step {g g' : ℝ → ℝ} {R p ε : ℝ} (hp : -1 < p)
    (hg : ContinuousOn g (Icc 0 R)) (hg0 : g 0 = 0) (hg' : ContinuousOn g' (Ioc 0 R))
    (hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r)
    (hint : IntervalIntegrable (fun r => g' r ^ 2 / r ^ p) volume 0 R)
    (hε : 0 < ε) (hεR : ε ≤ R) :
    ∫ r in ε..R, g r ^ 2 / r ^ (p + 2) ≤
      (2 / (p + 1)) ^ 2 * ∫ r in (0 : ℝ)..R, g' r ^ 2 / r ^ p := by
  set q := p + 1 with hq_def
  have hq : 0 < q := by linarith
  have hsubI : Icc ε R ⊆ Ioc 0 R := fun r hr => ⟨hε.trans_le hr.1, hr.2⟩
  have hsubI' : Icc ε R ⊆ Icc 0 R := fun r hr => ⟨hε.le.trans hr.1, hr.2⟩
  have hpos : ∀ r ∈ Icc ε R, 0 < r := fun r hr => hε.trans_le hr.1
  -- the functions
  set φ : ℝ → ℝ := fun r => g r ^ 2 * r ^ (-q) with hφ
  set φ' : ℝ → ℝ := fun r => 2 * g r * g' r * r ^ (-q) + g r ^ 2 * (-q * r ^ (-q - 1))
    with hφ'
  set F : ℝ → ℝ := fun r => g r ^ 2 / r ^ (p + 2) with hF
  set G : ℝ → ℝ := fun r => g' r ^ 2 / r ^ p with hG
  have hrpow_cont : ∀ c : ℝ, ContinuousOn (fun r : ℝ => r ^ c) (Icc ε R) := fun c =>
    continuousOn_id.rpow_const (fun r hr => Or.inl (hpos r hr).ne')
  have hgc : ContinuousOn g (Icc ε R) := hg.mono hsubI'
  have hg'c : ContinuousOn g' (Icc ε R) := hg'.mono hsubI
  have hφc : ContinuousOn φ (Icc ε R) := (hgc.pow 2).mul (hrpow_cont _)
  have hφ'c : ContinuousOn φ' (Icc ε R) :=
    (((continuousOn_const.mul hgc).mul hg'c).mul (hrpow_cont _)).add
      ((hgc.pow 2).mul (continuousOn_const.mul (hrpow_cont _)))
  have hFc : ContinuousOn F (Icc ε R) :=
    (hgc.pow 2).div (hrpow_cont _) (fun r hr => (Real.rpow_pos_of_pos (hpos r hr) _).ne')
  have hGc : ContinuousOn G (Icc ε R) :=
    (hg'c.pow 2).div (hrpow_cont _) (fun r hr => (Real.rpow_pos_of_pos (hpos r hr) _).ne')
  have hφd : ∀ r ∈ Ioo ε R, HasDerivAt φ (φ' r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hε.trans hr.1).ne'
    have h1 := (hderiv r ⟨hε.trans hr.1, hr.2⟩).pow 2
    have h2 := Real.hasDerivAt_rpow_const (p := -q) (Or.inl hr0)
    convert h1.mul h2 using 1
    simp only [hφ', Pi.pow_apply]
    push_cast
    ring
  -- FTC on `[ε, R]`
  have hFTC : ∫ r in ε..R, φ' r = φ R - φ ε :=
    integral_eq_sub_of_hasDerivAt_of_le hεR hφc hφd (hφ'c.intervalIntegrable_of_Icc hεR)
  -- pointwise: `(q/2) F + φ' ≤ (2/q) G` on `[ε, R]`
  have hpt : ∀ r ∈ Icc ε R, q / 2 * F r + φ' r ≤ 2 / q * G r := by
    intro r hr
    have hr0 := hpos r hr
    set ρ := r ^ (-q) with hρ
    have hρpos : 0 < ρ := Real.rpow_pos_of_pos hr0 _
    have e1 : r ^ (-q - 1) = ρ / r := Real.rpow_sub_one hr0.ne' _
    have e2 : F r = g r ^ 2 * (ρ / r) := by
      simp only [hF]
      rw [div_eq_mul_inv, ← Real.rpow_neg hr0.le, ← e1]
      congr 2; ring
    have e3 : G r = g' r ^ 2 * (ρ * r) := by
      simp only [hG]
      rw [div_eq_mul_inv, ← Real.rpow_neg hr0.le, hρ, ← Real.rpow_add_one hr0.ne']
      congr 2; ring
    have e4 : φ' r = 2 * g r * g' r * ρ + g r ^ 2 * (-q * (ρ / r)) := by
      simp only [hφ']; rw [e1]
    rw [e2, e3, e4]
    -- reduce to `(q g - 2 r g')² ≥ 0`
    have key : 2 / q * (g' r ^ 2 * (ρ * r)) -
        (q / 2 * (g r ^ 2 * (ρ / r)) + (2 * g r * g' r * ρ + g r ^ 2 * (-q * (ρ / r)))) =
        ρ * (q * g r - 2 * r * g' r) ^ 2 / (2 * q * r) := by
      field_simp; ring
    have : 0 ≤ ρ * (q * g r - 2 * r * g' r) ^ 2 / (2 * q * r) := by positivity
    linarith
  have hint_le : ∫ r in ε..R, (q / 2 * F r + φ' r) ≤ ∫ r in ε..R, 2 / q * G r :=
    intervalIntegral.integral_mono_on hεR
      ((continuousOn_const.mul hFc).add hφ'c |>.intervalIntegrable_of_Icc hεR)
      ((continuousOn_const.mul hGc).intervalIntegrable_of_Icc hεR) hpt
  have hFi : IntervalIntegrable (fun r => q / 2 * F r) volume ε R :=
    (hFc.intervalIntegrable_of_Icc hεR).const_mul _
  rw [intervalIntegral.integral_add hFi
    (hφ'c.intervalIntegrable_of_Icc hεR), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hFTC] at hint_le
  -- boundary terms
  have hφR : 0 ≤ φ R := by
    simp only [hφ]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hε.le.trans hεR) _)
  have hbdry := hardy_boundary hp hg hg0 hg' hderiv hint hε hεR
  set Jε := ∫ r in (0 : ℝ)..ε, g' r ^ 2 / r ^ p with hJε
  set Jr := ∫ r in ε..R, G r with hJr
  have hφε : φ ε ≤ Jε / q := by
    simp only [hφ]
    have hεq : ε ^ q * ε ^ (-q) = 1 := by
      rw [← Real.rpow_add hε]; simp
    have hpos' : 0 < ε ^ (-q) := Real.rpow_pos_of_pos hε _
    calc g ε ^ 2 * ε ^ (-q) ≤ Jε * (ε ^ q / q) * ε ^ (-q) :=
          mul_le_mul_of_nonneg_right hbdry hpos'.le
      _ = Jε / q * (ε ^ q * ε ^ (-q)) := by ring
      _ = Jε / q := by rw [hεq, mul_one]
  have hJε0 : 0 ≤ Jε := intervalIntegral.integral_nonneg hε.le
    (fun r hr => div_nonneg (sq_nonneg _) (Real.rpow_nonneg hr.1 _))
  have hsplit : ∫ r in (0 : ℝ)..R, G r = Jε + Jr := by
    rw [hJε, hJr, intervalIntegral.integral_add_adjacent_intervals]
    · exact hint.mono_set (by rw [uIcc_of_le hε.le, uIcc_of_le (hε.le.trans hεR)];
                              exact Icc_subset_Icc_right hεR)
    · exact hint.mono_set (by rw [uIcc_of_le hεR, uIcc_of_le (hε.le.trans hεR)];
                              exact Icc_subset_Icc_left hε.le)
  rw [hsplit]
  set I := ∫ r in ε..R, F r with hI
  -- `(q/2) I ≤ (2/q) Jr + Jε/q`
  have h1 : q / 2 * I ≤ 2 / q * Jr + Jε / q := by linarith
  have h2 : I ≤ 2 / q * (2 / q * Jr + Jε / q) := by
    have : I = 2 / q * (q / 2 * I) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (2 / q) ^ 2 * (Jε + Jr) - 2 / q * (2 / q * Jr + Jε / q) = 2 / q ^ 2 * Jε := by
    field_simp; ring
  have h4 : 0 ≤ 2 / q ^ 2 * Jε := by positivity
  linarith

/-- External node EXT:hardy-inequality (form used by MG-H2, (H2b)):
**one-dimensional weighted Hardy inequality.** Let `p > -1`, `R ≥ 0`, and `g` continuous on
`[0, R]` with `g(0) = 0`, differentiable on `(0, R)` with derivative `g'` continuous on `(0, R]`,
and `∫₀^R g'²/r^p < ∞`. Then `g²/r^{p+2}` is integrable on `[0, R]` and
`∫₀^R g²/r^{p+2} ≤ (2/(p+1))² ∫₀^R g'²/r^p`. -/
theorem hardy_weighted {g g' : ℝ → ℝ} {R p : ℝ} (hR : 0 ≤ R) (hp : -1 < p)
    (hg : ContinuousOn g (Icc 0 R)) (hg0 : g 0 = 0) (hg' : ContinuousOn g' (Ioc 0 R))
    (hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r)
    (hint : IntervalIntegrable (fun r => g' r ^ 2 / r ^ p) volume 0 R) :
    IntervalIntegrable (fun r => g r ^ 2 / r ^ (p + 2)) volume 0 R ∧
      ∫ r in (0 : ℝ)..R, g r ^ 2 / r ^ (p + 2) ≤
        (2 / (p + 1)) ^ 2 * ∫ r in (0 : ℝ)..R, g' r ^ 2 / r ^ p := by
  rcases hR.eq_or_lt with hR0 | hRpos
  · subst hR0
    refine ⟨IntervalIntegrable.refl, ?_⟩
    simp
  set F : ℝ → ℝ := fun r => g r ^ 2 / r ^ (p + 2) with hF
  set C := (2 / (p + 1)) ^ 2 * ∫ r in (0 : ℝ)..R, g' r ^ 2 / r ^ p with hC
  set a : ℕ → ℝ := fun n => R * (1 / ((n : ℝ) + 1)) with ha
  have ha_pos : ∀ n, 0 < a n := fun n => by simp only [ha]; positivity
  have ha_le : ∀ n, a n ≤ R := by
    intro n
    simp only [ha]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
    simpa [ha] using this
  have hFnn : ∀ r, 0 ≤ r → 0 ≤ F r := fun r hr =>
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg hr _)
  have hFcont : ∀ ε, 0 < ε → ContinuousOn F (Icc ε R) := by
    intro ε hε
    have hpos : ∀ r ∈ Icc ε R, 0 < r := fun r hr => hε.trans_le hr.1
    exact ((hg.mono fun r hr => ⟨hε.le.trans hr.1, hr.2⟩).pow 2).div
      (continuousOn_id.rpow_const (fun r hr => Or.inl (hpos r hr).ne'))
      (fun r hr => (Real.rpow_pos_of_pos (hpos r hr) _).ne')
  have hstep : ∀ n, ∫ r in a n..R, F r ≤ C := fun n =>
    hardy_step hp hg hg0 hg' hderiv hint (ha_pos n) (ha_le n)
  have hIoc : IntegrableOn F (Ioc 0 R) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := C) (l := atTop)
      (fun n => ?_) ha_lim (Eventually.of_forall fun n => ?_)
    · exact ((hFcont _ (ha_pos n)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have hnn : ∀ r ∈ Ioc (a n) R, ‖F r‖ = F r := fun r hr =>
        by rw [Real.norm_eq_abs, abs_of_nonneg (hFnn r ((ha_pos n).le.trans hr.1.le))]
      rw [setIntegral_congr_fun measurableSet_Ioc hnn, ← intervalIntegral.integral_of_le (ha_le n)]
      exact hstep n
  have hII : IntervalIntegrable F volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hIoc
  refine ⟨hII, ?_⟩
  -- pass to the limit `ε → 0` using continuity of `x ↦ ∫_x^R F`
  have hIcc : IntegrableOn F (uIcc 0 R) := by
    rw [uIcc_of_le hR, integrableOn_Icc_iff_integrableOn_Ioc]; exact hIoc
  have hcont := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) hIcc
  rw [uIcc_of_le hR] at hcont
  have hlim : Tendsto (fun n => ∫ r in a n..R, F r) atTop (𝓝 (∫ r in (0 : ℝ)..R, F r)) := by
    have hw : Tendsto a atTop (𝓝[Icc 0 R] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_lim, Eventually.of_forall fun n =>
        ⟨(ha_pos n).le, ha_le n⟩⟩
    exact (hcont 0 ⟨le_rfl, hR⟩).tendsto.comp hw
  exact le_of_tendsto' hlim hstep

/-- External node EXT:hardy-inequality (form used by MG-H2, (H2b)):
**Hardy inequality with constant 1** (the case `p = 1`). If `g` is continuous on `[0, R]`,
`g(0) = 0`, `g' = dg/dr` is continuous on `(0, R]` and `∫₀^R g'²/r < ∞`, then
`∫₀^R g²/r³ ≤ ∫₀^R g'²/r` (and the left side is finite). -/
theorem hardy_cube {g g' : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : ContinuousOn g (Icc 0 R)) (hg0 : g 0 = 0) (hg' : ContinuousOn g' (Ioc 0 R))
    (hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r)
    (hint : IntervalIntegrable (fun r => g' r ^ 2 / r) volume 0 R) :
    IntervalIntegrable (fun r => g r ^ 2 / r ^ 3) volume 0 R ∧
      ∫ r in (0 : ℝ)..R, g r ^ 2 / r ^ 3 ≤ ∫ r in (0 : ℝ)..R, g' r ^ 2 / r := by
  have hint' : IntervalIntegrable (fun r => g' r ^ 2 / r ^ (1 : ℝ)) volume 0 R := by
    simpa using hint
  have h := hardy_weighted hR (by norm_num : (-1 : ℝ) < 1) hg hg0 hg' hderiv hint'
  have e : ∀ r : ℝ, r ^ ((1 : ℝ) + 2) = r ^ 3 := fun r => by
    rw [show (1 : ℝ) + 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [e, Real.rpow_one] at h
  norm_num at h
  exact h

/-- External node EXT:hardy-inequality (form used by MG-H2, (H2b), in its own
variables): **Hardy with constant 1 applied to `rξ`, with `ξ(0) = 0`.** On a null slice
`[0, R]`, let `ξ` be continuous on `[0, R]` and `dw` (standing for `∂_r w`) continuous on
`(0, R]`, with `∂_r(rξ) = -r ∂_r w` on `(0, R)` ((B1-ξ)) and
`∫₀^R r (∂_r w)² < ∞`. Then `∫₀^R ξ²/r ≤ ∫₀^R r (∂_r w)²` (and the left side is finite). -/
theorem hardy_MGH2 {ξ dw : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hξ : ContinuousOn ξ (Icc 0 R)) (hdw : ContinuousOn dw (Ioc 0 R))
    (hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt (fun r => r * ξ r) (-(r * dw r)) r)
    (hint : IntervalIntegrable (fun r => r * dw r ^ 2) volume 0 R) :
    IntervalIntegrable (fun r => ξ r ^ 2 / r) volume 0 R ∧
      ∫ r in (0 : ℝ)..R, ξ r ^ 2 / r ≤ ∫ r in (0 : ℝ)..R, r * dw r ^ 2 := by
  have e1 : ∀ r : ℝ, (r * ξ r) ^ 2 / r ^ 3 = ξ r ^ 2 / r := by
    intro r
    rcases eq_or_ne r 0 with h | h
    · subst h; simp
    · field_simp
  have e2 : ∀ r : ℝ, (-(r * dw r)) ^ 2 / r = r * dw r ^ 2 := by
    intro r
    rcases eq_or_ne r 0 with h | h
    · subst h; simp
    · field_simp
  have hint' : IntervalIntegrable (fun r => (-(r * dw r)) ^ 2 / r) volume 0 R := by
    simpa only [e2] using hint
  have h := hardy_cube (g := fun r => r * ξ r) (g' := fun r => -(r * dw r)) hR
    (continuousOn_id.mul hξ) (by simp) ((continuousOn_id.mul hdw).neg) hderiv hint'
  simp only [e1, e2] at h
  exact h

end Ext
end CriticalCollapse
