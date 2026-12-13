module

public import CriticalCollapse.Proofs.Abel2.SupBounds
public import CriticalCollapse.Proofs.YClass.Y1

/-!
# GT-CT-AB2 preparatory regularity input

Source: L.410–419, using GT-CT-Y1
L.113–124. This file records the Hölder regularity of the input second derivative,
which is the input to the Marchaud step in GT-CT-AB2.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set YClass intervalIntegral

/-- The second-derivative operator `M τ`,
`M[q](τ) = 2q(τ) + (1/2)∫₀¹ xq(τx)(1-x)^(-1/2) dx +
(1/2)∫₀¹ x(q(τ)-q(τx))(1-x)^(-3/2) dx`; at the vertex it is `(8/3)q(0)`. -/
noncomputable def gtCtAb2M (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if τ = 0 then (8 / 3) * q 0 else
    2 * q τ + (1 / 2) * (∫ x in (0 : ℝ)..1,
      x * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) +
    (1 / 2) * (∫ x in (0 : ℝ)..1,
      x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)))

/-- Graph node GT-CT-AB2: Yα input data have a
β-Hölder second derivative, with β = α − 1/2, by the predecessor GT-CT-Y1. -/
theorem gtCtAb2_inputSecondDerivativeHolder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) :
    MemC2Holder (α - 1 / 2) ℓ f ∧
      holderSemi (α - 1 / 2) ℓ (iteratedDerivWithin 2 f (Icc 0 ℓ)) ≤
        yc2 α * ySemi α ℓ f := by
  exact gtCtY1_memC2Holder hα hf

/-- Auxiliary input to the Marchaud step of GT-CT-AB2: for `q = f''`, the scaled function
`h(σ) = σ q(σ)` is globally α-Hölder on `[0,ℓ]`. This follows by combining the weighted local
Yα bound near the vertex with the ordinary C² bound away from it.
-/
theorem gtCtAb2_scaledSecondHolder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY α ℓ f) :
    ∃ C ≥ 0, ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ,
      |x * iteratedDerivWithin 2 f (Icc 0 ℓ) x -
        y * iteratedDerivWithin 2 f (Icc 0 ℓ) y| ≤ C * |x - y| ^ α := by
  let q : ℝ → ℝ := iteratedDerivWithin 2 f (Icc 0 ℓ)
  let M : ℝ := ckNorm 2 ℓ f
  let S : ℝ := ySemi α ℓ f
  let C : ℝ := max (S + M) (5 * M)
  have hM : 0 ≤ M := ckNorm_nonneg
  have hS : 0 ≤ S := ySemi_nonneg
  refine ⟨C, le_max_of_le_left (add_nonneg hS hM), ?_⟩
  intro x hx y hy
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have hqM : |q y| ≤ M := abs_le_ckNorm hf.1 (by norm_num) hy
  set d : ℝ := |x - y|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [abs_le]
    constructor <;> nlinarith [hx.2, hy.2, hℓ1]
  by_cases hdpos : 0 < d
  · have hdα : d ≤ d ^ α := by
      have hpow := Real.rpow_le_rpow_of_exponent_ge hdpos hd1 hα.2.le
      rwa [Real.rpow_one] at hpow
    by_cases hclose : d ≤ x / 2
    · have hxp : 0 < x := by dsimp [d] at hclose; nlinarith [hdpos]
      have hs := le_wSemi (m := 2) (α := α) (ℓ := ℓ) (f := f) hf.2
        hxp hx.2 hy0 hy.2 (by simpa [d] using hdpos) hclose
      have hxhalf : x ≤ x ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge hxp (hx.2.trans hℓ1)
          (show (1 / 2 : ℝ) ≤ 1 by norm_num)
        simpa using h
      have hfirst : x * |q x - q y| ≤ S * d ^ α := by
        have hle := mul_le_mul_of_nonneg_right hxhalf (abs_nonneg (q x - q y))
        have hs' : x ^ (1 / 2 : ℝ) * |q x - q y| ≤ S * d ^ α := by
          change x ^ (1 / 2 : ℝ) * |q x - q y| ≤ S * d ^ α at hs
          exact hs
        exact hle.trans hs'
      have hqM : |q y| ≤ M := by
        dsimp [q, M]
        exact abs_le_ckNorm hf.1 (by norm_num) hy
      have hiden : x * q x - y * q y = x * (q x - q y) + (x - y) * q y := by ring
      have htri : |x * q x - y * q y| ≤ x * |q x - q y| + d * |q y| := by
        rw [hiden]
        calc |x * (q x - q y) + (x - y) * q y|
            ≤ |x * (q x - q y)| + |(x - y) * q y| := abs_add_le _ _
          _ = x * |q x - q y| + |x - y| * |q y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hx0]
          _ = x * |q x - q y| + d * |q y| := by simp [d]
      have hbound : |x * q x - y * q y| ≤ (S + M) * d ^ α := by
        calc |x * q x - y * q y|
            ≤ S * d ^ α + M * d := by
              calc _ ≤ x * |q x - q y| + d * |q y| := htri
                _ ≤ S * d ^ α + M * d :=
                  add_le_add hfirst (by
                    calc d * |q y| = |q y| * d := by ring
                      _ ≤ M * d := mul_le_mul_of_nonneg_right hqM hd0)
          _ ≤ (S + M) * d ^ α := by
              have hpow : 0 ≤ d ^ α := Real.rpow_nonneg hd0 α
              nlinarith [mul_nonneg hM (sub_nonneg.mpr hdα)]
      have hC : S + M ≤ C := by dsimp [C]; exact le_max_left _ _
      exact hbound.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hd0 α))
    · have hxtwo : x < 2 * d := by nlinarith [hclose]
      have hyx : y ≤ x + d := by
        have hdxy : |y - x| = d := by dsimp [d]; rw [abs_sub_comm]
        have habs : |y - x| ≤ d := le_of_eq hdxy
        have hle := (abs_le.mp habs).2
        linarith
      have hsum : x + y ≤ 5 * d := by nlinarith [hxtwo, hyx]
      have hqMx : |q x| ≤ M := by
        dsimp [q, M]
        exact abs_le_ckNorm hf.1 (by norm_num) hx
      have htri : |x * q x - y * q y| ≤ x * |q x| + y * |q y| := by
        calc |x * q x - y * q y| ≤ |x * q x| + |y * q y| := abs_sub _ _
          _ = x * |q x| + y * |q y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hy0]
      have hbound : |x * q x - y * q y| ≤ 5 * M * d ^ α := by
        calc |x * q x - y * q y|
            ≤ M * (x + y) := by
              calc _ ≤ x * M + y * M := by
                    exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left hqMx hx0)
                      (mul_le_mul_of_nonneg_left hqM hy0))
                _ = M * (x + y) := by ring
          _ ≤ M * (5 * d) := mul_le_mul_of_nonneg_left hsum hM
          _ ≤ 5 * M * d ^ α := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hdα)]
      have hC : 5 * M ≤ C := by dsimp [C]; exact le_max_right _ _
      exact hbound.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hd0 α))
  · have hdzero : d = 0 := le_antisymm (le_of_not_gt hdpos) hd0
    have hxy : x = y := by
      dsimp [d] at hdzero
      linarith [abs_eq_zero.mp hdzero]
    subst y
    have hα0 : 0 < α := by linarith [hα.1]
    simp [d, hα0.ne']

end CriticalCollapse.Flat
