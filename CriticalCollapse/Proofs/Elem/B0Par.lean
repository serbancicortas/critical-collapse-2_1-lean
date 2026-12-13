module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace CriticalCollapse
namespace Elem

/--, parameter definitions (L.5-L29): `c := +√((2n-1)/(2n))`, the positive root
(sign fixed by the node B0-PAR; the paper fixes only `c²`). -/
noncomputable def b0c (n : ℕ) : ℝ := Real.sqrt ((2 * (n : ℝ) - 1) / (2 * (n : ℝ)))

/--, parameter definitions (L.5-L29): `α = c²(c²+1)`. -/
noncomputable def b0alpha (n : ℕ) : ℝ := b0c n ^ 2 * (b0c n ^ 2 + 1)

/--, parameter definitions (L.5-L29): `z = -2 - 1/(2c²)`. -/
noncomputable def b0z (n : ℕ) : ℝ := -2 - 1 / (2 * b0c n ^ 2)

/--, parameter definitions (L.5-L29): `K := 4^z |Λ|^{1/c²}`. -/
noncomputable def b0K (n : ℕ) (Λ : ℝ) : ℝ := (4 : ℝ) ^ b0z n * |Λ| ^ (1 / b0c n ^ 2)

/--, parameter definitions (L.5-L29): the curve `v_𝒞(u) := -K |u|^{c²+2}`. -/
noncomputable def b0vC (n : ℕ) (Λ : ℝ) (u : ℝ) : ℝ := -b0K n Λ * |u| ^ (b0c n ^ 2 + 2)

private lemma natCast_ge_four {n : ℕ} (hn : 4 ≤ n) : (4 : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast hn

/-- `c² = (2n-1)/(2n)` for `n ≥ 1`. -/
lemma b0c_sq_eq (n : ℕ) (hn : 4 ≤ n) : b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  have h4 := natCast_ge_four hn
  unfold b0c
  rw [Real.sq_sqrt]
  apply div_nonneg <;> linarith

/-- Graph node B0-PAR (b0-par, L66-L71): `c = +√((2n-1)/(2n)) > 0`. -/
theorem b0Par_c_pos (n : ℕ) (hn : 4 ≤ n) : 0 < b0c n := by
  have h4 := natCast_ge_four hn
  unfold b0c
  apply Real.sqrt_pos.mpr
  apply div_pos <;> linarith

/-- Graph node B0-PAR (b0-par, L66-L71): `c² = 1 - 1/(2n)`. -/
theorem b0Par_c_sq (n : ℕ) (hn : 4 ≤ n) : b0c n ^ 2 = 1 - 1 / (2 * (n : ℝ)) := by
  have h4 := natCast_ge_four hn
  rw [b0c_sq_eq n hn]
  field_simp

/-- Graph node B0-PAR (b0-par, L66-L71): `c² ∈ [7/8, 1) ⊂ [3/4, 1)`. -/
theorem b0Par_c_sq_mem (n : ℕ) (hn : 4 ≤ n) :
    b0c n ^ 2 ∈ Set.Ico (7 / 8 : ℝ) 1 ∧ Set.Ico (7 / 8 : ℝ) 1 ⊆ Set.Ico (3 / 4 : ℝ) 1 := by
  have h4 := natCast_ge_four hn
  refine ⟨?_, fun x hx => ⟨by linarith [hx.1], hx.2⟩⟩
  rw [b0Par_c_sq n hn]
  have hpos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  have h2 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  constructor <;> linarith

/-- Graph node B0-PAR (b0-par, L66-L71): `α = c² + c⁴ = 2 - 3/(2n) + 1/(4n²)`. -/
theorem b0Par_alpha (n : ℕ) (hn : 4 ≤ n) :
    b0alpha n = b0c n ^ 2 + b0c n ^ 4 ∧
      b0alpha n = 2 - 3 / (2 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2) := by
  have h4 := natCast_ge_four hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc := b0Par_c_sq n hn
  constructor
  · unfold b0alpha; ring
  · unfold b0alpha
    rw [hc]
    field_simp
    ring

/-- Graph node B0-PAR (b0-par, L66-L71): `2 - α = (6n-1)/(4n²) ∈ (0,1)`. -/
theorem b0Par_two_sub_alpha (n : ℕ) (hn : 4 ≤ n) :
    2 - b0alpha n = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) ∧
      2 - b0alpha n ∈ Set.Ioo (0 : ℝ) 1 := by
  have h4 := natCast_ge_four hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have heq : 2 - b0alpha n = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    have := (b0Par_alpha n hn).2
    rw [this]
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by positivity
  constructor
  · apply div_pos <;> nlinarith
  · rw [div_lt_one hpos]; nlinarith

/-- Graph node B0-PAR (b0-par, L66-L71): `c² + α = c²(c²+2)` (and `1 + α/c² = c²+2`). -/
theorem b0Par_c_sq_add_alpha (n : ℕ) (hn : 4 ≤ n) :
    b0c n ^ 2 + b0alpha n = b0c n ^ 2 * (b0c n ^ 2 + 2) ∧
      1 + b0alpha n / b0c n ^ 2 = b0c n ^ 2 + 2 := by
  have hc := b0Par_c_pos n hn
  have hc2 : b0c n ^ 2 ≠ 0 := by positivity
  constructor
  · unfold b0alpha; ring
  · unfold b0alpha; field_simp; ring

/-- `K > 0` for `Λ < 0` (needed for (P1)). -/
lemma b0K_pos (n : ℕ) {Λ : ℝ} (hΛ : Λ < 0) : 0 < b0K n Λ := by
  unfold b0K
  have : 0 < |Λ| := abs_pos.mpr hΛ.ne
  positivity

private lemma mul_rpow_lt_one_iff {K a w : ℝ} (hK : 0 < K) (ha : 0 < a) (hw : 0 < w) :
    K * a ^ w < 1 ↔ a < K ^ (-(1 / w)) := by
  have h1 : K * a ^ w < 1 ↔ a ^ w < K⁻¹ := by
    rw [mul_comm, ← one_div, lt_div_iff₀ hK]
  have h2 : K ^ (-(1 / w)) = (K⁻¹) ^ w⁻¹ := by
    rw [one_div, Real.rpow_neg hK.le, Real.inv_rpow hK.le]
  rw [h1, h2, Real.lt_rpow_inv_iff_of_pos ha.le (inv_nonneg.mpr hK.le) hw]

/-- Graph node B0-PAR (b0-par, L66-L71), condition (P1): for `u_in < 0`,
`v_𝒞(u) > u` on `[u_in, 0)` iff `|u_in| < K^{-1/(c²+1)}`. -/
theorem b0Par_P1 (n : ℕ) (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ} (huIn : uIn < 0) :
    (∀ u ∈ Set.Ico uIn 0, b0vC n Λ u > u) ↔
      |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))) := by
  have hK := b0K_pos n hΛ
  have hc := b0Par_c_pos n hn
  have hw : 0 < b0c n ^ 2 + 1 := by positivity
  -- pointwise reformulation
  have key : ∀ u : ℝ, u < 0 →
      (b0vC n Λ u > u ↔ |u| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))) := by
    intro u hu
    have hua : 0 < |u| := abs_pos.mpr hu.ne
    have hneg : |u| = -u := abs_of_neg hu
    rw [← mul_rpow_lt_one_iff hK hua hw]
    unfold b0vC
    have hsplit : |u| ^ (b0c n ^ 2 + 2) = |u| ^ (b0c n ^ 2 + 1) * |u| := by
      rw [show b0c n ^ 2 + 2 = (b0c n ^ 2 + 1) + 1 by ring, Real.rpow_add hua, Real.rpow_one]
    have hp : 0 < |u| ^ (b0c n ^ 2 + 1) := Real.rpow_pos_of_pos hua _
    rw [hsplit]
    generalize |u| ^ (b0c n ^ 2 + 1) = t at hp ⊢
    constructor
    · intro h
      by_contra hcon
      replace hcon := not_lt.mp hcon
      nlinarith [mul_pos hK hp]
    · intro h
      nlinarith [mul_pos hK hp]
  constructor
  · intro h
    exact (key uIn huIn).1 (h uIn ⟨le_rfl, huIn⟩)
  · intro h u hu
    have hu0 : u < 0 := hu.2
    apply (key u hu0).2
    have : |u| ≤ |uIn| := by
      rw [abs_of_neg hu0, abs_of_neg huIn]; linarith [hu.1]
    linarith

/-- Graph node B0-PAR (b0-par, L66-L71): all parameter identities of the node for an integer
`n ≥ 4` and `Λ < 0`: `c > 0`, `c² = 1 - 1/(2n) ∈ [7/8,1) ⊂ [3/4,1)`, `α = c² + c⁴`,
`2 - α = (6n-1)/(4n²) ∈ (0,1)`, `c² + α = c²(c²+2)`, and (P1) for every `u_in < 0`. -/
theorem b0Par (n : ℕ) (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    0 < b0c n ∧ b0c n ^ 2 = 1 - 1 / (2 * (n : ℝ)) ∧
      b0c n ^ 2 ∈ Set.Ico (7 / 8 : ℝ) 1 ∧ Set.Ico (7 / 8 : ℝ) 1 ⊆ Set.Ico (3 / 4 : ℝ) 1 ∧
      b0alpha n = b0c n ^ 2 + b0c n ^ 4 ∧
      2 - b0alpha n = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) ∧
      2 - b0alpha n ∈ Set.Ioo (0 : ℝ) 1 ∧
      b0c n ^ 2 + b0alpha n = b0c n ^ 2 * (b0c n ^ 2 + 2) ∧
      (∀ uIn : ℝ, uIn < 0 → ((∀ u ∈ Set.Ico uIn 0, b0vC n Λ u > u) ↔
        |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))))) :=
  ⟨b0Par_c_pos n hn, b0Par_c_sq n hn, (b0Par_c_sq_mem n hn).1, (b0Par_c_sq_mem n hn).2,
    (b0Par_alpha n hn).1, (b0Par_two_sub_alpha n hn).1, (b0Par_two_sub_alpha n hn).2,
    (b0Par_c_sq_add_alpha n hn).1, fun _ h => b0Par_P1 n hn hΛ h⟩

end Elem
end CriticalCollapse
