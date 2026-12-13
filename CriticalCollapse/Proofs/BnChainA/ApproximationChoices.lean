module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BNC09-Rp-LOC, internal cutoff choice
. The smooth cutoff used in step 1 exists;
it is not an additional hypothesis of the root existence theorem. -/
theorem bnc09RpLoc_cutoff_choice :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 4 χ ∧
      (∀ x ∈ Icc (0:ℝ) 1, χ x=1) ∧ (∀ x ≥ (2:ℝ), χ x=0) := by
  refine ⟨fun x => 1-Real.smoothTransition (x-1),?_,?_,?_⟩
  · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  · intro x hx
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [hx.2]),sub_zero]
  · intro x hx
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self]

/-- Graph node BNC09-Rp-LOC, internal shrinking sequence
. The sequence is chosen after the common H
and before epsilon; it is positive, decreasing, below H/4 and tends
to zero. It is not a root source hypothesis. -/
theorem bnc09RpLoc_scale_choice {H : ℝ} (hH : 0 < H) :
    ∃ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) ∧ (∀ n, ρ n < H/4) ∧
      Antitone ρ ∧ Tendsto ρ atTop (𝓝 0) := by
  let ρ := fun n : ℕ => (H/8)*(1/((n:ℝ)+1))
  refine ⟨ρ,?_,?_,?_,?_⟩
  · intro n
    dsimp [ρ]
    positivity
  · intro n
    have hi : 1/((n:ℝ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
      norm_num
    have hb := mul_le_mul_of_nonneg_left hi (show 0 ≤ H/8 by positivity)
    dsimp [ρ]
    linarith
  · intro n m hnm
    have hnm' : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hnm
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ H/8 by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · simpa only [ρ,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (H/8)

end CriticalCollapse.BnChainA
