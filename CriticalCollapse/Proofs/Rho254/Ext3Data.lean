module

public import CriticalCollapse.Proofs.YClass.Y3Restrict
public import CriticalCollapse.Proofs.YClass.YRestrict

/-!
# C3-CT-MAIN#rho-extension: fixed absolute data of `E₃`, the cap, and Lemma FAR

Source: §1.3 (L.95-L.145), Lemma FAR §2.1 (L.161-L.175), proof
of EXT₃ §2.5 (L.280-L.322).

Contents (route-neutral, elementary parts of the node):
* the reflection nodes `λ = (1/2, 1/3, 1/4, 1/5)` and weights `c = (−160, 1215, −2304, 1250)`
  with the moment identities `Σ_j c_j(−λ_j)^m = 1` for `m = 0,1,2,3` (L.97-L.106);
* the absolute sums `A_m := Σ_j |c_j| λ_j^m`: `A₀ = 4929`, `A₁ = 1311`, `A₂ = 369`, `A₃ = 111`,
  and `c_E := 4929` (L.100-L.101);
* `ρ̂ := min(ρ_*, 1/2)`, `L := 2ρ̂ ≤ 1`, and the cap: `(17/32)δ ≤ L` for `δ ≤ (64/17)ρ̂`
  (clause (b), L.118-L.121);
* Lemma FAR (two-step chaining away from the vertex, L.163-L.175) for the within-domain
  derivatives of the frozen `𝒴` carriers.

The reflection operator `E₃` itself and Lemma REFL are not in this file.
-/

@[expose] public section
namespace CriticalCollapse.Rho254
open Set YClass

/-- The reflection nodes `λ_j` of EXT₃. -/
noncomputable def ext3Lam : Fin 4 → ℝ := ![1 / 2, 1 / 3, 1 / 4, 1 / 5]

/-- The reflection weights `c_j 1` of the Lagrange
basis on the nodes `−λ_j`. -/
noncomputable def ext3C : Fin 4 → ℝ := ![-160, 1215, -2304, 1250]

/-- `A_m := Σ_j |c_j| λ_j^m`. -/
noncomputable def ext3A (m : ℕ) : ℝ := ∑ j, |ext3C j| * ext3Lam j ^ m

/-- `c_E := 4929`. -/
def cE : ℝ := 4929

/-- Graph node C3-CT-MAIN#rho-extension (a), moment identities (checked at
L.103-L.106): `Σ_j c_j (−λ_j)^m = 1` for `m = 0, 1, 2, 3`. -/
theorem ext3_moments :
    (∑ j, ext3C j * (-ext3Lam j) ^ 0) = 1 ∧ (∑ j, ext3C j * (-ext3Lam j) ^ 1) = 1 ∧
    (∑ j, ext3C j * (-ext3Lam j) ^ 2) = 1 ∧ (∑ j, ext3C j * (-ext3Lam j) ^ 3) = 1 := by
  simp only [ext3C, ext3Lam, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-- Graph node C3-CT-MAIN#rho-extension (a), the absolute sums:
`A₀ = 4929`, `A₁ = 1311`, `A₂ = 369`, `A₃ = 111`. -/
theorem ext3A_values :
    ext3A 0 = 4929 ∧ ext3A 1 = 1311 ∧ ext3A 2 = 369 ∧ ext3A 3 = 111 := by
  simp only [ext3A, ext3C, ext3Lam, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

/-- `c_E = A₀` and `A_m ≤ A₀` for `m ≤ 3 λ_j ≤ 1`). -/
theorem ext3A_le_cE : cE = ext3A 0 ∧ ∀ m ≤ 3, ext3A m ≤ cE := by
  obtain ⟨h0, h1, h2, h3⟩ := ext3A_values
  refine ⟨by rw [h0]; rfl, fun m hm => ?_⟩
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  · rw [h0]; norm_num [cE]
  · rw [h1]; norm_num [cE]
  · rw [h2]; norm_num [cE]
  · rw [h3]; norm_num [cE]

/-- `ρ̂ := min(ρ_*, 1/2)`. -/
noncomputable def rhoHat (ρ : ℝ) : ℝ := min ρ (1 / 2)

/-- Graph node C3-CT-MAIN#rho-extension (b), the data interval and the cap
(proof L.327): for `ρ_* > 0`, `0 < ρ̂ ≤ ρ_*`, `L := 2ρ̂ ≤ 1`, and the
domain condition `(17/32)δ ≤ L` of CORE holds for every `δ ≤ (64/17)ρ̂`. -/
theorem c3CtMainRhoExtension_cap (ρ : ℝ) (hρ : 0 < ρ) :
    0 < rhoHat ρ ∧ rhoHat ρ ≤ ρ ∧ rhoHat ρ ≤ 1 / 2 ∧ 2 * rhoHat ρ ≤ 1 ∧
    ∀ δ, δ ≤ 64 / 17 * rhoHat ρ → 17 / 32 * δ ≤ 2 * rhoHat ρ := by
  have h1 : rhoHat ρ ≤ ρ := min_le_left _ _
  have h2 : rhoHat ρ ≤ 1 / 2 := min_le_right _ _
  refine ⟨lt_min hρ (by norm_num), h1, h2, by linarith, fun δ hδ => by linarith⟩

/-- Graph node C3-CT-MAIN#rho-extension, Lemma FAR: for the
`m`-th within-domain derivative `q` of `f` on `[0,ρ]` with bounded weighted quotient set, and
`X, Y ∈ [ρ/2, ρ]`,
`ρ^½ |q(X) − q(Y)| ≤ 2^(3/2−α) [q]_(w,ρ) |X−Y|^α`
(two admissible steps through the midpoint, each of length `|X−Y|/2 ≤ ρ/4`). -/
theorem far_chain {m : ℕ} {α ρ X Y : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ)
    (hb : BddAbove (wSet m α ρ f))
    (hX : X ∈ Icc (ρ / 2) ρ) (hY : Y ∈ Icc (ρ / 2) ρ) :
    ρ ^ (1 / 2 : ℝ) *
        |iteratedDerivWithin m f (Icc 0 ρ) X - iteratedDerivWithin m f (Icc 0 ρ) Y|
      ≤ (2 : ℝ) ^ (3 / 2 - α) * wSemi m α ρ f * |X - Y| ^ α := by
  set q := iteratedDerivWithin m f (Icc 0 ρ) with hq
  set S := wSemi m α ρ f with hS
  have hS0 : 0 ≤ S := wSemi_nonneg
  have hρh : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρ.le _
  have hpow : (2 : ℝ) ^ (3 / 2 - α) = 2 * Real.sqrt 2 * (2 : ℝ) ^ (-α) := by
    rw [Real.rpow_sub two_pos, Real.rpow_neg two_pos.le, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    ring
  by_cases hXY : X = Y
  · subst hXY
    simp only [sub_self, abs_zero, mul_zero]
    positivity
  have hd : 0 < |X - Y| := abs_pos.mpr (sub_ne_zero.mpr hXY)
  have hdα : 0 ≤ |X - Y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  set Z := (X + Y) / 2 with hZ
  have hZmem : Z ∈ Icc (ρ / 2) ρ := ⟨by rw [hZ]; linarith [hX.1, hY.1], by rw [hZ]; linarith [hX.2, hY.2]⟩
  have hXZ : |X - Z| = |X - Y| / 2 := by
    rw [hZ, show X - (X + Y) / 2 = (X - Y) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hZY : |Z - Y| = |X - Y| / 2 := by
    rw [hZ, show (X + Y) / 2 - Y = (X - Y) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hXYρ : |X - Y| ≤ ρ / 2 := by
    rw [abs_le]; constructor <;> linarith [hX.1, hX.2, hY.1, hY.2]
  -- one admissible step with base `B ∈ [ρ/2, ρ]` and target `T`
  have step : ∀ B T : ℝ, B ∈ Icc (ρ / 2) ρ → T ∈ Icc (ρ / 2) ρ → |B - T| = |X - Y| / 2 →
      ρ ^ (1 / 2 : ℝ) * |q B - q T| ≤ Real.sqrt 2 * (2 : ℝ) ^ (-α) * S * |X - Y| ^ α := by
    intro B T hB hT hBT
    have hB0 : 0 < B := by linarith [hB.1]
    have hBT0 : 0 < |B - T| := by rw [hBT]; positivity
    have hBT2 : |B - T| ≤ B / 2 := by rw [hBT]; linarith [hB.1]
    have hmain := le_wSemi hb hB0 hB.2 (by linarith [hT.1] : 0 ≤ T) hT.2 hBT0 hBT2
    rw [← hq, ← hS, hBT, Real.div_rpow (abs_nonneg _) (by norm_num)] at hmain
    have e : |X - Y| ^ α / (2 : ℝ) ^ α = |X - Y| ^ α * (2 : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
    rw [e] at hmain
    have hρB : ρ ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * B ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by norm_num) hB0.le]
      exact Real.rpow_le_rpow hρ.le (by linarith [hB.1]) (by norm_num)
    have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    calc ρ ^ (1 / 2 : ℝ) * |q B - q T| ≤ Real.sqrt 2 * B ^ (1 / 2 : ℝ) * |q B - q T| :=
          mul_le_mul_of_nonneg_right hρB (abs_nonneg _)
      _ = Real.sqrt 2 * (B ^ (1 / 2 : ℝ) * |q B - q T|) := by ring
      _ ≤ Real.sqrt 2 * (S * (|X - Y| ^ α * (2 : ℝ) ^ (-α))) :=
          mul_le_mul_of_nonneg_left hmain hsq0
      _ = Real.sqrt 2 * (2 : ℝ) ^ (-α) * S * |X - Y| ^ α := by ring
  have s1 := step X Z hX hZmem hXZ
  have s2 := step Z Y hZmem hY hZY
  have htri : |q X - q Y| ≤ |q X - q Z| + |q Z - q Y| := abs_sub_le _ _ _
  calc ρ ^ (1 / 2 : ℝ) * |q X - q Y|
      ≤ ρ ^ (1 / 2 : ℝ) * (|q X - q Z| + |q Z - q Y|) := mul_le_mul_of_nonneg_left htri hρh
    _ = ρ ^ (1 / 2 : ℝ) * |q X - q Z| + ρ ^ (1 / 2 : ℝ) * |q Z - q Y| := by ring
    _ ≤ Real.sqrt 2 * (2 : ℝ) ^ (-α) * S * |X - Y| ^ α +
        Real.sqrt 2 * (2 : ℝ) ^ (-α) * S * |X - Y| ^ α := add_le_add s1 s2
    _ = (2 : ℝ) ^ (3 / 2 - α) * S * |X - Y| ^ α := by rw [hpow]; ring

end CriticalCollapse.Rho254
