module

public import Mathlib
public import CriticalCollapse.Proofs.Abel.AbelInversion

/-!
# C¹ extension of a function on `[0,ℓ]` to `ℝ` (infrastructure for GT-CT-AB2#sup-bounds (ii))

Affine continuation past both endpoints. Used to differentiate `τ ↦ ∫₀¹ g(τx) k(x) dx` on the
closed interval with the open-ball dominated-differentiation lemma.
-/

@[expose] public section

namespace CriticalCollapse.Abel2

open Set Filter Topology MeasureTheory CriticalCollapse.Abel

/-- The affine continuation of `g` past `0` and `ℓ` with slopes `h 0`, `h ℓ`. -/
noncomputable def c1Extend (ℓ : ℝ) (g h : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y < 0 then g 0 + h 0 * y else if y ≤ ℓ then g y else g ℓ + h ℓ * (y - ℓ)

lemma c1Extend_eq {ℓ : ℝ} {g h : ℝ → ℝ} {y : ℝ} (hy : y ∈ Icc 0 ℓ) : c1Extend ℓ g h y = g y := by
  simp [c1Extend, not_lt.2 hy.1, hy.2]

lemma hasDerivAt_c1Extend {ℓ : ℝ} (hℓ : 0 < ℓ) {g h : ℝ → ℝ}
    (hg : ∀ y ∈ Icc 0 ℓ, HasDerivWithinAt g (h y) (Icc 0 ℓ) y) (y : ℝ) :
    HasDerivAt (c1Extend ℓ g h) (h (projIcc 0 ℓ hℓ.le y)) y := by
  -- the three pieces
  have hL : ∀ z ∈ Iic (0 : ℝ), c1Extend ℓ g h z = g 0 + h 0 * z := by
    intro z hz
    rcases hz.lt_or_eq with hz | hz
    · simp [c1Extend, hz]
    · subst hz; simp [c1Extend, hℓ.le]
  have hR : ∀ z ∈ Ici ℓ, c1Extend ℓ g h z = g ℓ + h ℓ * (z - ℓ) := by
    intro z hz
    rcases (show ℓ ≤ z from hz).lt_or_eq with hz | hz
    · simp [c1Extend, not_lt.2 (hℓ.le.trans hz.le), not_le.2 hz]
    · subst hz; simp [c1Extend, not_lt.2 hℓ.le]
  have affL : HasDerivAt (fun z => g 0 + h 0 * z) (h 0) y := by
    simpa using ((hasDerivAt_id y).const_mul (h 0)).const_add (g 0)
  have affR : HasDerivAt (fun z => g ℓ + h ℓ * (z - ℓ)) (h ℓ) y := by
    simpa using (((hasDerivAt_id y).sub_const ℓ).const_mul (h ℓ)).const_add (g ℓ)
  have hmid : ∀ z ∈ Icc 0 ℓ, HasDerivWithinAt (c1Extend ℓ g h) (h z) (Icc 0 ℓ) z :=
    fun z hz => (hg z hz).congr (fun w hw => c1Extend_eq hw) (c1Extend_eq hz)
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [projIcc_of_le_left hℓ.le hy.le]
    refine affL.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz using hL z (le_of_lt hz)
  · subst hy
    rw [projIcc_left]
    have h1 : HasDerivWithinAt (c1Extend ℓ g h) (h 0) (Iic 0) 0 :=
      affL.hasDerivWithinAt.congr (fun z hz => hL z hz) (hL 0 le_rfl)
    have h2 : HasDerivWithinAt (c1Extend ℓ g h) (h 0) (Ici 0) 0 :=
      (hmid 0 ⟨le_rfl, hℓ.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hℓ)
    have h12 := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h12
  rcases lt_trichotomy y ℓ with hyl | hyl | hyl
  · rw [projIcc_of_mem hℓ.le ⟨hy.le, hyl.le⟩]
    exact (hmid y ⟨hy.le, hyl.le⟩).hasDerivAt (Icc_mem_nhds hy hyl)
  · subst hyl
    rw [projIcc_right]
    have h1 : HasDerivWithinAt (c1Extend y g h) (h y) (Iic y) y :=
      (hmid y ⟨hℓ.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hℓ)
    have h2 : HasDerivWithinAt (c1Extend y g h) (h y) (Ici y) y :=
      affR.hasDerivWithinAt.congr (fun z hz => hR z hz) (hR y le_rfl)
    have h12 := h1.union h2
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h12
  · rw [projIcc_of_right_le hℓ.le hyl.le]
    refine affR.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hyl] with z hz using hR z (le_of_lt hz)


/-- Differentiation under the integral (step 1) for a globally `C¹`
function: `d/dτ ∫₀¹ G(τx) k(x) dx = ∫₀¹ x G′(τx) k(x) dx`, `k(x) = (1−x)^{−1/2}`. -/
lemma hasDerivAt_kernelIntegral {G G' : ℝ → ℝ} (hG : ∀ y, HasDerivAt G (G' y) y)
    (hG' : Continuous G') (τ₀ : ℝ) :
    HasDerivAt (fun τ => ∫ x in (0 : ℝ)..1, G (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
      (∫ x in (0 : ℝ)..1, x * G' (τ₀ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) τ₀ := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  have hk : AEStronglyMeasurable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume :=
    ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(|τ₀| + 1)) (|τ₀| + 1)) hG'.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith [abs_nonneg τ₀], by
    linarith [abs_nonneg τ₀]⟩)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun τ x => G (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
    (F' := fun τ x => x * G' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
    (bound := fun x => B * (1 - x) ^ (-(1 / 2 : ℝ)))
    (x₀ := τ₀) (s := Ioo (τ₀ - 1) (τ₀ + 1))
    (Ioo_mem_nhds (show τ₀ - 1 < τ₀ by linarith) (show τ₀ < τ₀ + 1 by linarith))
    (Eventually.of_forall fun τ =>
      ((hGc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hk).restrict)
    (intervalIntegrable_one_sub_rpow.continuousOn_mul
      (hGc.comp (continuous_const.mul continuous_id)).continuousOn)
    (((continuous_id.mul (hG'.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
      hk).restrict)
    (Eventually.of_forall fun t ht τ hτ => by
      rw [uIoc_of_le zero_le_one] at ht
      have hmem : τ * t ∈ Icc (-(|τ₀| + 1)) (|τ₀| + 1) := by
        have h1 : |τ| ≤ |τ₀| + 1 := by
          rw [abs_le]; constructor <;> cases abs_cases τ₀ <;> linarith [hτ.1, hτ.2]
        have h2 : |τ * t| ≤ |τ₀| + 1 := by
          rw [abs_mul, abs_of_pos ht.1]
          nlinarith [abs_nonneg τ, ht.2]
        exact abs_le.1 h2
      have hkn := rpow_neg_half_nonneg (1 - t)
      rw [norm_mul, norm_mul, Real.norm_eq_abs t, abs_of_pos ht.1, Real.norm_eq_abs (_ ^ _),
        abs_of_nonneg hkn]
      have := hB _ hmem
      have hb : t * ‖G' (τ * t)‖ ≤ B := by nlinarith [norm_nonneg (G' (τ * t)), ht.2, ht.1]
      exact mul_le_mul_of_nonneg_right hb hkn)
    (intervalIntegrable_one_sub_rpow.const_mul B)
    (Eventually.of_forall fun t _ τ _ => by
      have h1 : HasDerivAt (fun y : ℝ => y * t) t τ := by
        simpa using (hasDerivAt_id τ).mul_const t
      have h2 := (hG (τ * t)).comp τ h1
      exact (h2.mul_const ((1 - t) ^ (-(1 / 2 : ℝ)))).congr_deriv (by ring))
  exact h.2

end CriticalCollapse.Abel2
