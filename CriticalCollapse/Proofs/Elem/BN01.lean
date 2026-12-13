module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

namespace CriticalCollapse
namespace Elem

open Filter Topology Asymptotics

/-- BRANCH-NEGATIVE (L.91-L99), node BN-01: the cutoff parameter `u_ε := -2^{-1/ε}`. -/
noncomputable def uEps (ε : ℝ) : ℝ := -((2 : ℝ) ^ (-(1 / ε)))

/-- BRANCH-NEGATIVE (L.91-L99), node BN-01: `ε₁ := 1 / log₂(1/|u_in|)`. -/
noncomputable def eps1 (uIn : ℝ) : ℝ := 1 / Real.logb 2 (1 / |uIn|)

lemma uEps_neg {ε : ℝ} (_hε : 0 < ε) : uEps ε < 0 := by
  unfold uEps
  have : 0 < (2 : ℝ) ^ (-(1 / ε)) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

lemma abs_uEps (ε : ℝ) : |uEps ε| = (2 : ℝ) ^ (-(1 / ε)) := by
  unfold uEps
  rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]

/-- Graph node BN-01 (bn-01, L91-L99): `ε ↦ u_ε` is continuous on `(0,∞)`. -/
theorem bn01_continuousOn : ContinuousOn uEps (Set.Ioi 0) := by
  intro ε hε
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have h1 : ContinuousAt (fun ε : ℝ => -(1 / ε)) ε :=
    ((continuousAt_const.div continuousAt_id hε0)).neg
  have h2 : ContinuousAt (fun ε : ℝ => (2 : ℝ) ^ (-(1 / ε))) ε :=
    ContinuousAt.comp (g := fun x : ℝ => (2 : ℝ) ^ x) (Real.continuousAt_const_rpow (by norm_num)) h1
  exact (h2.neg).continuousWithinAt

/-- Graph node BN-01 (bn-01, L91-L99): `ε ↦ u_ε` is strictly decreasing on `(0,∞)`. -/
theorem bn01_strictAntiOn : StrictAntiOn uEps (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  unfold uEps
  have h1 : -(1 / a) < -(1 / b) := by
    have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha' hab
    linarith
  have := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) h1
  linarith

/-- Graph node BN-01 (bn-01, L91-L99): `u_ε → 0⁻` as `ε → 0⁺`. -/
theorem bn01_tendsto_zero : Tendsto uEps (𝓝[>] 0) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · -- tends to 0
    have h1 : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun ε : ℝ => -(1 / ε)) (𝓝[>] 0) atBot := tendsto_neg_atTop_atBot.comp h1
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : Tendsto (fun x : ℝ => (2 : ℝ) ^ x) atBot (𝓝 0) := by
      have h4 : Tendsto (fun x : ℝ => x * Real.log 2) atBot atBot :=
        Filter.Tendsto.atBot_mul_const hlog tendsto_id
      have h5 := Real.tendsto_exp_atBot.comp h4
      refine h5.congr (fun x => ?_)
      simp [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have h6 := (h3.comp h2).neg
    rw [neg_zero] at h6
    exact h6
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact uEps_neg hε

/-- Graph node BN-01 (bn-01, L91-L99): for `u_in < 0`,
`u_in < u_ε ↔ log₂(1/|u_in|) < 1/ε` (valid for every `ε > 0`). -/
theorem bn01_uIn_lt_uEps_iff {uIn : ℝ} (huIn : uIn < 0) {ε : ℝ} (hε : 0 < ε) :
    uIn < uEps ε ↔ Real.logb 2 (1 / |uIn|) < 1 / ε := by
  have hu : 0 < |uIn| := abs_pos.mpr huIn.ne
  have h1 : uIn < uEps ε ↔ |uEps ε| < |uIn| := by
    rw [abs_of_neg huIn, abs_of_neg (uEps_neg hε)]
    constructor <;> intro h <;> linarith
  rw [h1, abs_uEps]
  rw [← Real.logb_lt_logb_iff (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hu,
    Real.logb_rpow (by norm_num) (by norm_num)]
  have e : Real.logb 2 (1 / |uIn|) = -Real.logb 2 |uIn| := by rw [one_div, Real.logb_inv]
  rw [e]
  constructor <;> intro h <;> linarith

/-- Graph node BN-01 (bn-01, L91-L99): `u_in < u_ε < 0 ↔ ε < ε₁ := 1/log₂(1/|u_in|)`,
for `ε > 0`.  Under-specification of the node: `ε₁` is meaningful (positive) only when
`|u_in| < 1`, so this theorem assumes `-1 < u_in < 0` (the paper has `|u_in| ≤ U_B0` small). -/
theorem bn01_between_iff {uIn : ℝ} (huIn : uIn < 0) (huIn1 : -1 < uIn) {ε : ℝ} (hε : 0 < ε) :
    (uIn < uEps ε ∧ uEps ε < 0) ↔ ε < eps1 uIn := by
  have hu : 0 < |uIn| := abs_pos.mpr huIn.ne
  have hlt1 : |uIn| < 1 := by rw [abs_of_neg huIn]; linarith
  have hL : 0 < Real.logb 2 (1 / |uIn|) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ hu]; linarith
  rw [bn01_uIn_lt_uEps_iff huIn hε]
  unfold eps1
  rw [lt_one_div hL hε]
  exact ⟨fun h => h.1, fun h => ⟨h, uEps_neg hε⟩⟩

/-- Graph node BN-01 (bn-01, L91-L99), hypothesis form: `|u_ε|^{-2ε} = 4` for `ε > 0`. -/
theorem bn01_abs_rpow_neg_two_eps {ε : ℝ} (hε : 0 < ε) : |uEps ε| ^ (-2 * ε) = 4 := by
  rw [abs_uEps, ← Real.rpow_mul (by norm_num)]
  have : -(1 / ε) * (-2 * ε) = 2 := by field_simp
  rw [this]; norm_num

/-- Graph node BN-01 (bn-01, L91-L99): `|u_ε|^a = 2^{-a/ε}` for `ε > 0`. -/
theorem bn01_abs_rpow {ε : ℝ} (a : ℝ) : |uEps ε| ^ a = (2 : ℝ) ^ (-(a / ε)) := by
  rw [abs_uEps, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma two_rpow_neg_mul_div_isLittleO {a : ℝ} (ha : 0 < a) :
    (fun ε : ℝ => (2 : ℝ) ^ (-(a / ε))) =o[𝓝[>] 0] (fun ε : ℝ => ε) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- t * exp (-(a log 2) t) → 0 as t → ∞
  have h1 : Tendsto (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-(a * Real.log 2) * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (a * Real.log 2) (by positivity)
  have h2 : Tendsto (fun ε : ℝ => (1 / ε) ^ (1 : ℝ) * Real.exp (-(a * Real.log 2) * (1 / ε)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1' : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    exact h1.comp h1'
  rw [isLittleO_iff_tendsto']
  · refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    rw [Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * -(a / ε) = -(a * Real.log 2) * (1 / ε) := by ring
    rw [this]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    intro h
    exact absurd h (ne_of_gt hε)

/-- Graph node BN-01 (bn-01, L91-L99): for every `a > 0`, `|u_ε|^a = o(ε)` as `ε → 0⁺`.
(This is the statement used for `a = 2 - α`.) -/
theorem bn01_rpow_isLittleO {a : ℝ} (ha : 0 < a) :
    (fun ε : ℝ => |uEps ε| ^ a) =o[𝓝[>] 0] (fun ε : ℝ => ε) := by
  refine (two_rpow_neg_mul_div_isLittleO ha).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun ε => (bn01_abs_rpow a).symm

/-- Graph node BN-01 (bn-01, L91-L99): `|u_ε|^{2-α} = o(ε)` for the `α = α(n)` of B0-PAR, `n ≥ 4`. -/
theorem bn01_rpow_two_sub_alpha (n : ℕ) (hn : 4 ≤ n) :
    (fun ε : ℝ => |uEps ε| ^ (2 - b0alpha n)) =o[𝓝[>] 0] (fun ε : ℝ => ε) :=
  bn01_rpow_isLittleO (b0Par_two_sub_alpha n hn).2.1

/-- Graph node BN-01 (bn-01, L91-L99): for `η > 0`, `|u_ε|^η ≤ ε` for all small `ε > 0`. -/
theorem bn01_rpow_le_eps {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, |uEps ε| ^ η ≤ ε := by
  have h := (bn01_rpow_isLittleO hη).def (c := 1) one_pos
  filter_upwards [h, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  have hnn : 0 ≤ |uEps ε| ^ η := Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hε0'.le] at hε
  linarith

/-- Graph node BN-01 (bn-01, L91-L99): `|u_ε|^{ε²} = 2^{-ε}` for `ε > 0`. -/
theorem bn01_abs_rpow_sq {ε : ℝ} (hε : 0 < ε) : |uEps ε| ^ (ε ^ 2) = (2 : ℝ) ^ (-ε) := by
  rw [bn01_abs_rpow]
  congr 1
  field_simp

/-- Graph node BN-01 (bn-01, L91-L99): `|u_ε|^{ε²} = 1 + O(ε)`; explicitly
`0 ≤ 1 - |u_ε|^{ε²} ≤ ε log 2` for `ε > 0`. -/
theorem bn01_rpow_sq_bound {ε : ℝ} (hε : 0 < ε) :
    0 ≤ 1 - |uEps ε| ^ (ε ^ 2) ∧ 1 - |uEps ε| ^ (ε ^ 2) ≤ ε * Real.log 2 := by
  rw [bn01_abs_rpow_sq hε, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 ≤ ε * Real.log 2 := by positivity
  have e : Real.log 2 * -ε = -(ε * Real.log 2) := by ring
  rw [e]
  constructor
  · have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    linarith
  · have := Real.add_one_le_exp (-(ε * Real.log 2))
    linarith

/-- Graph node BN-01 (bn-01, L91-L99): `|u_ε|^{ε²} = 1 + O(ε)` as `ε → 0⁺`. -/
theorem bn01_rpow_sq_isBigO :
    (fun ε : ℝ => |uEps ε| ^ (ε ^ 2) - 1) =O[𝓝[>] 0] (fun ε : ℝ => ε) := by
  refine IsBigO.of_bound (Real.log 2) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨h1, h2⟩ := bn01_rpow_sq_bound hε'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε', abs_sub_comm,
    abs_of_nonneg h1]
  linarith

/-- Graph node BN-01 (bn-01, L91-L99): uniform lower bound on compact `ε`-ranges:
for `0 < ε₁' ≤ ε ≤ ε₂'`, `|u_ε| ≥ 2^{-1/ε₁'} > 0`. -/
theorem bn01_lower_bound {e1 e2 : ℝ} (he1 : 0 < e1) :
    0 < (2 : ℝ) ^ (-(1 / e1)) ∧ ∀ ε ∈ Set.Icc e1 e2, (2 : ℝ) ^ (-(1 / e1)) ≤ |uEps ε| := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  intro ε hε
  rw [abs_uEps]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : 1 / ε ≤ 1 / e1 := one_div_le_one_div_of_le he1 hε.1
  linarith

/-- Graph node BN-01 (bn-01, L91-L99): all clauses of the node, for `n ≥ 4` (so that
`2 - α > 0`), `η > 0`, `-1 < u_in < 0` (see the note on `bn01_between_iff`). -/
theorem bn01 (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη : 0 < η) {uIn : ℝ} (huIn : uIn < 0)
    (huIn1 : -1 < uIn) :
    ContinuousOn uEps (Set.Ioi 0) ∧ StrictAntiOn uEps (Set.Ioi 0) ∧
      Tendsto uEps (𝓝[>] 0) (𝓝[<] 0) ∧
      (∀ ε : ℝ, 0 < ε → ((uIn < uEps ε ∧ uEps ε < 0) ↔ ε < eps1 uIn)) ∧
      (fun ε : ℝ => |uEps ε| ^ (2 - b0alpha n)) =o[𝓝[>] 0] (fun ε : ℝ => ε) ∧
      (fun ε : ℝ => |uEps ε| ^ (ε ^ 2) - 1) =O[𝓝[>] 0] (fun ε : ℝ => ε) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, |uEps ε| ^ η ≤ ε) ∧
      (∀ e1 e2 : ℝ, 0 < e1 → ∀ ε ∈ Set.Icc e1 e2, (2 : ℝ) ^ (-(1 / e1)) ≤ |uEps ε|) :=
  ⟨bn01_continuousOn, bn01_strictAntiOn, bn01_tendsto_zero,
    fun _ hε => bn01_between_iff huIn huIn1 hε, bn01_rpow_two_sub_alpha n hn,
    bn01_rpow_sq_isBigO, bn01_rpow_le_eps hη,
    fun _ _ he1 => (bn01_lower_bound he1).2⟩

end Elem
end CriticalCollapse
