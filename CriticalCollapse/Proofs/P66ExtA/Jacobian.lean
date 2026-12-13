module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P66-JAC (P66-CLOSE §2.2, Step 4): the sharp coefficient
22 in the third inverse-coordinate derivative, from the two background
log-gamma derivative bounds. This is the numerical estimate in J3. -/
theorem jacobianThird_bound {ε κ A t J p q : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ) (_hA : 0 ≤ A) (_ht : 0 ≤ t)
    (hJ : |J| ≤ κ) (hp : |p| ≤ 2 * A ^ 2 * t)
    (hq : |q| ≤ 3 * A ^ 4 * t ^ 2) :
    |ε * (2 - ε) * J ^ 3 * (2 * (ε * (2 - ε)) * p ^ 2 + q)| ≤
      22 * ε * κ ^ 3 * A ^ 4 * t ^ 2 := by
  have hs : 0 ≤ ε * (2 - ε) := mul_nonneg hε (by linarith)
  have hs1 : ε * (2 - ε) ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
  have hs2 : ε * (2 - ε) ≤ 2 * ε := by nlinarith [sq_nonneg ε]
  have hp2 : p ^ 2 ≤ 4 * A ^ 4 * t ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg p) hp 2
    rw [sq_abs] at h
    nlinarith [h]
  have hinner : |2 * (ε * (2 - ε)) * p ^ 2 + q| ≤ 11 * A ^ 4 * t ^ 2 := by
    calc
      _ ≤ |2 * (ε * (2 - ε)) * p ^ 2| + |q| := abs_add_le _ _
      _ = 2 * (ε * (2 - ε)) * p ^ 2 + |q| := by
        rw [abs_of_nonneg (by positivity)]
      _ ≤ 2 * 1 * (4 * A ^ 4 * t ^ 2) + 3 * A ^ 4 * t ^ 2 := by gcongr
      _ = _ := by ring
  calc
    _ = (ε * (2 - ε)) * |J| ^ 3 * |2 * (ε * (2 - ε)) * p ^ 2 + q| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_pow]
    _ ≤ (2 * ε) * κ ^ 3 * (11 * A ^ 4 * t ^ 2) := by gcongr
    _ = _ := by ring

section JacInput
variable
    {A V₀ ε₀ : ℝ} (hA : 1 ≤ A) (hε₀ : 0 < ε₀)
    {u lo width : ℝ → ℝ} {inv logGamma : ℝ → ℝ → ℝ} {β : ℝ}
    (hP66Jac : ∀ ε ∈ Ioo 0 ε₀,
      (∀ w ∈ Icc 0 (width ε),
        let S := Icc (lo ε) (width ε)
        let J := derivWithin (inv ε) S w
        (128 * A ^ 2)⁻¹ ≤ 2 / A ^ 2 ∧
        2 / A ^ 2 ≤ J ∧ J ≤ 128 * A ^ 2 ∧
        iteratedDerivWithin 2 (inv ε) S w =
          ε * (2 - ε) * J ^ 2 * derivWithin (logGamma ε) (Icc 0 V₀) (inv ε w) ∧
        |iteratedDerivWithin 2 (inv ε) S w| ≤
          4 * ε * (128 * A ^ 2) ^ 2 * A ^ 2 * |u ε| ^ β ∧
        iteratedDerivWithin 3 (inv ε) S w =
          ε * (2 - ε) * J ^ 3 *
            (2 * (ε * (2 - ε)) * (derivWithin (logGamma ε) (Icc 0 V₀) (inv ε w)) ^ 2 +
              iteratedDerivWithin 2 (logGamma ε) (Icc 0 V₀) (inv ε w)) ∧
        |iteratedDerivWithin 3 (inv ε) S w| ≤
          22 * ε * (128 * A ^ 2) ^ 3 * A ^ 4 * |u ε| ^ (2 * β)) ∧
      ContDiffOn ℝ 4 (inv ε) (Icc (lo ε) (width ε)) ∧
      (128 * A ^ 2)⁻¹ * V₀ ≤ width ε ∧ width ε ≤ (128 * A ^ 2) * V₀)

include hA hε₀ hP66Jac

/-- Graph node P:exterior-region-epsilon-proposition#tilde-v-extension-bounds
(TeX L.2779–2782): drop the extra epsilon factors of P66-JAC while keeping
one constant and one epsilon threshold for the entire outgoing interval.
The hypothesis states J0/J2/J3/J4/W directly, including the identities. -/
theorem exteriorRegionEpsilonProposition_tildeVExtensionBounds_of_inputs :
    ∃ C > 0, ∃ δ > 0, ∀ ε ∈ Ioo 0 δ, ∀ w ∈ Icc 0 (width ε),
      C⁻¹ ≤ derivWithin (inv ε) (Icc (lo ε) (width ε)) w ∧
      derivWithin (inv ε) (Icc (lo ε) (width ε)) w ≤ C ∧
      |iteratedDerivWithin 2 (inv ε) (Icc (lo ε) (width ε)) w| ≤ C * |u ε| ^ β ∧
      |iteratedDerivWithin 3 (inv ε) (Icc (lo ε) (width ε)) w| ≤ C * |u ε| ^ (2 * β) := by
  let κ := 128 * A ^ 2
  let C := κ + 4 * κ ^ 2 * A ^ 2 + 22 * κ ^ 3 * A ^ 4
  have ha : 0 ≤ A := by linarith
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hc : 0 < C := by dsimp [C]; positivity
  have h2n : 0 ≤ 4 * κ ^ 2 * A ^ 2 := by positivity
  have h3n : 0 ≤ 22 * κ ^ 3 * A ^ 4 := by positivity
  have hkC : κ ≤ C := by dsimp [C]; linarith
  have h2C : 4 * κ ^ 2 * A ^ 2 ≤ C := by dsimp [C]; linarith
  have h3C : 22 * κ ^ 3 * A ^ 4 ≤ C := by dsimp [C]; linarith
  refine ⟨C, hc, min ε₀ 1, lt_min hε₀ zero_lt_one, ?_⟩
  intro ε hε w hw
  have he : ε ∈ Ioo 0 ε₀ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have he1 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨hlo, hj, hju, hid2, hb2, hid3, hb3⟩ := (hP66Jac ε he).1 w hw
  refine ⟨(inv_le_inv₀ hc hk).mpr hkC |>.trans (hlo.trans hj), hju.trans hkC, ?_, ?_⟩
  · calc
      _ ≤ 4 * ε * κ ^ 2 * A ^ 2 * |u ε| ^ β := hb2
      _ ≤ 4 * 1 * κ ^ 2 * A ^ 2 * |u ε| ^ β := by gcongr
      _ ≤ C * |u ε| ^ β := by nlinarith [Real.rpow_nonneg (abs_nonneg (u ε)) β]
  · calc
      _ ≤ 22 * ε * κ ^ 3 * A ^ 4 * |u ε| ^ (2 * β) := hb3
      _ ≤ 22 * 1 * κ ^ 3 * A ^ 4 * |u ε| ^ (2 * β) := by gcongr
      _ ≤ C * |u ε| ^ (2 * β) := by
        nlinarith [Real.rpow_nonneg (abs_nonneg (u ε)) (2 * β)]

/-- Graph node P66-VSHARP-POS (P66-BOOTSTRAP §4, width row): the
Jacobian constant gives a positive epsilon-independent forward-coordinate
lower bound and a strict half-width margin for every admissible epsilon. -/
theorem p66VSharpPos_of_inputs (hV₀ : 0 < V₀) :
    0 < (128 * A ^ 2)⁻¹ ∧
    0 < (128 * A ^ 2)⁻¹ * V₀ / 2 ∧
    ∀ ε ∈ Ioo 0 ε₀,
      (128 * A ^ 2)⁻¹ * V₀ ≤ width ε ∧
      (128 * A ^ 2)⁻¹ * V₀ / 2 < width ε := by
  have hk : 0 < (128 * A ^ 2)⁻¹ := by
    have : 0 < A := by linarith
    positivity
  have hp : 0 < (128 * A ^ 2)⁻¹ * V₀ := mul_pos hk hV₀
  refine ⟨hk, half_pos hp, ?_⟩
  intro ε hε
  have hw := (hP66Jac ε hε).2.2.1
  exact ⟨hw, by linarith⟩

end JacInput

end CriticalCollapse.P66ExtA
