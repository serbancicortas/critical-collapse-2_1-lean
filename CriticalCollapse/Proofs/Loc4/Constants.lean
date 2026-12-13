module

public import Mathlib

/-!
# LOC4-INV#constants: the constants recursion and the starting iterate

Combinatorial numbers: Bell numbers `𝔟_j` (Mathlib's `Nat.bell`) and Fubini
numbers `𝔣_j = Σ_k S(j,k) k!`. The LOC4-TAME constants `b_m`, `c_m`. The
GT-CT-14 threshold `δ₁₄(𝐌) δ₁₄ : ℝ → ℝ` here.
The sequence `κ : ℕ → ℝ` stands for `κ_j ≥ max(1, ‖F‖_{C^j(J)})`, non-decreasing in `j`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4

open Set

/-- Fubini numbers `𝔣_j := Σ_k S(j,k) k!`. -/
def fubini (j : ℕ) : ℕ := ∑ k ∈ Finset.range (j + 1), Nat.stirlingSecond j k * k.factorial

/-- `b_m := 10 (3/2)^{⌊m/2⌋}` (LOC4-TAME). -/
def bConst (m : ℕ) : ℚ := 10 * (3 / 2 : ℚ) ^ (m / 2)

/-- `c_m` of LOC4-TAME:
`⌊(m+1)/2⌋2^{m+1}𝔟_{m−1} + 2𝔟_m + 2^{m+1}𝔟_{m−1} + ⌊m/2⌋(2^{m−1} + 4𝔟_{m−2}) + 2^{m−1}
 + 2𝔟_{m−1} + (3/2)^{⌊m/2⌋}[⌊m/2⌋2^{3m−4}𝔣_{m−2} + (2/3)(2^{m+1} + 2^{3m−2}𝔣_{m−1})]`
(used for `m ≥ 3`, so all the natural subtractions are exact). -/
def cConst (m : ℕ) : ℚ :=
  ((m + 1) / 2 : ℕ) * 2 ^ (m + 1) * (m - 1).bell + 2 * m.bell + 2 ^ (m + 1) * (m - 1).bell
    + (m / 2 : ℕ) * (2 ^ (m - 1) + 4 * (m - 2).bell) + 2 ^ (m - 1) + 2 * (m - 1).bell
    + (3 / 2 : ℚ) ^ (m / 2) * ((m / 2 : ℕ) * 2 ^ (3 * m - 4) * fubini (m - 2)
      + (2 / 3) * (2 ^ (m + 1) + 2 ^ (3 * m - 2) * fubini (m - 1)))

/-- `𝐌 := 4(1 + |Λ| + κ₂²)`. -/
noncomputable def bigM (Λ : ℝ) (κ : ℕ → ℝ) : ℝ := 4 * (1 + |Λ| + κ 2 ^ 2)

/-- `L₂ := 𝐌 + 1`. -/
noncomputable def L2 (Λ : ℝ) (κ : ℕ → ℝ) : ℝ := bigM Λ κ + 1

/-- `δ^{(2)} := min(1, δ₁₄(𝐌), (2𝐌)^{−½})`. -/
noncomputable def delta2 (δ₁₄ : ℝ → ℝ) (Λ : ℝ) (κ : ℕ → ℝ) : ℝ :=
  min 1 (min (δ₁₄ (bigM Λ κ)) ((2 * bigM Λ κ) ^ (-(1 / 2 : ℝ))))

/-- One step of the recursion: `M_j := 2κ_j + 2c_j L_{j−1}^{j+2} + (j+2)2^{j−3}κ_j²`, as a
function of `L_{j−1} j ≥ 3`). -/
noncomputable def MStep (κ : ℕ → ℝ) (j : ℕ) (Lprev : ℝ) : ℝ :=
  2 * κ j + 2 * (cConst j : ℝ) * Lprev ^ (j + 2) + (j + 2) * 2 ^ (j - 3) * κ j ^ 2

/-- `L_j L_j = L₂` for `j ≤ 2`, and `L_j := max(L_{j−1}, M_j)` for
`j ≥ 3`. -/
noncomputable def LSeq (Λ : ℝ) (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => L2 Λ κ
  | 1 => L2 Λ κ
  | 2 => L2 Λ κ
  | n + 3 => max (LSeq Λ κ (n + 2)) (MStep κ (n + 3) (LSeq Λ κ (n + 2)))

/-- `M_j := 2κ_j + 2c_j L_{j−1}^{j+2} + (j+2)2^{j−3}κ_j²` for `j ≥ 3`. -/
noncomputable def MSeq (Λ : ℝ) (κ : ℕ → ℝ) (j : ℕ) : ℝ := MStep κ j (LSeq Λ κ (j - 1))

/-- `δ_j := 1/(2 b_j L_{j−1})` for `j ≥ 3`. -/
noncomputable def deltaSeq (Λ : ℝ) (κ : ℕ → ℝ) (j : ℕ) : ℝ :=
  1 / (2 * (bConst j : ℝ) * LSeq Λ κ (j - 1))

/-- `min(δ^{(2)}, δ₃, …, δ_n)` (with `δ^{(2)}` alone for `n ≤ 2`). -/
noncomputable def deltaUpTo (δ₁₄ : ℝ → ℝ) (Λ : ℝ) (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => delta2 δ₁₄ Λ κ
  | 1 => delta2 δ₁₄ Λ κ
  | 2 => delta2 δ₁₄ Λ κ
  | n + 3 => min (deltaUpTo δ₁₄ Λ κ (n + 2)) (deltaSeq Λ κ (n + 3))

/-- `δ_{(m)} := min(δ^{(2)}, δ₃, …, δ_{m+1})`. -/
noncomputable def deltaM (δ₁₄ : ℝ → ℝ) (Λ : ℝ) (κ : ℕ → ℝ) (m : ℕ) : ℝ :=
  deltaUpTo δ₁₄ Λ κ (m + 1)

/-- `C_{(m)} := 3 L_m`. -/
noncomputable def CM (Λ : ℝ) (κ : ℕ → ℝ) (m : ℕ) : ℝ := 3 * LSeq Λ κ m

/-- The Abel-type operator `A[F](ρ,t) := (1/π)∫_{−1}^{1} F(t+ρs)(1−s²)^{−½} ds`
(FL-A). -/
noncomputable def opA (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / Real.pi) * ∫ s in (-1 : ℝ)..1, F (p.2 + p.1 * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))

/-- The Duhamel operator `D[H](ρ,t) := ½∫₀^ρ∫_{|t−τ|<ρ−σ} H(σ,τ) dτ dσ` (GT-CT-D1). -/
noncomputable def opD (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * ∫ σ in (0 : ℝ)..p.1, ∫ τ in (p.2 - (p.1 - σ))..(p.2 + (p.1 - σ)), H (σ, τ)

/-- `H⁰ := (A[F′])² + 2|Λ| F′` the derivative of `F` within
`J = [t₀, t₀+δ]`. -/
noncomputable def H0 (Λ : ℝ) (F : ℝ → ℝ) (t₀ δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  opA (derivWithin F (Icc t₀ (t₀ + δ))) p ^ 2 + 2 * |Λ|

/-- Graph node LOC4-INV#constants, starting iterate:
`X⁽⁰⁾ := (ρ + |Λ|ρ³/3, D[H⁰], A[F])`. (The constants of the node are `bigM`, `L2`,
`delta2`, `MSeq`, `LSeq`, `deltaSeq`, `deltaM`, `CM` above.) -/
noncomputable def X0 (Λ : ℝ) (F : ℝ → ℝ) (t₀ δ : ℝ) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun p => p.1 + |Λ| * p.1 ^ 3 / 3, opD (H0 Λ F t₀ δ), opA F)

/-- Sanity check of the combinatorial numbers. -/
theorem loc4_bell_fubini_values :
    (Nat.bell 1 = 1 ∧ Nat.bell 2 = 2 ∧ Nat.bell 3 = 5 ∧ Nat.bell 4 = 15) ∧
      (List.range 7).map fubini = [1, 1, 3, 13, 75, 541, 4683] := by
  refine ⟨?_, by decide⟩
  simp [Nat.bell, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]

/-- Sanity check against the source: `c₃ = 570`, `c₄ = 24032`, `c₅ = 1045566`,
`b₃ = 15`, `b₄ = b₅ = 45/2`. -/
theorem loc4_c3_b3 :
    cConst 3 = 570 ∧ cConst 4 = 24032 ∧ cConst 5 = 1045566 ∧ bConst 3 = 15 ∧
      bConst 4 = 45 / 2 ∧ bConst 5 = 45 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [cConst, bConst, fubini, Nat.bell, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ,
      Nat.stirlingSecond] <;> norm_num [Nat.choose]

end Loc4
end CriticalCollapse
