module

public import CriticalCollapse.Proofs.O2Chain.Algebra

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph nodes O2-J2 and O2-MJ (RR-O2 §0, §3.4, §4.4): the source
integer parameter supplies a strictly positive gap `2-alpha`. -/
theorem o2J2_positiveGap (n : ℕ) (hn : 4 ≤ n) (c : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    7 / 8 ≤ c ^ 2 ∧ c ^ 2 < 1 ∧ 0 < 2 - c ^ 2 * (c ^ 2 + 1) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hsmall : 1 / (2 * (n : ℝ)) ≤ 1 / 8 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc1 : c ^ 2 < 1 := by linarith
  have hcsq : (c ^ 2) ^ 2 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
  refine ⟨by linarith, hc1, ?_⟩
  nlinarith

/-- Graph nodes O2-J2 and O2-MJ ( correction C5;
RR-O2 §4.4): after any coefficient of `C theta` is fixed, a positive eta
cutoff leaves the reviewed spare exponent `(2-alpha)/4`. The cutoff is
chosen before epsilon and the initial cone. -/
theorem o2Mj_chooseExponentCutoff (n : ℕ) (hn : 4 ≤ n) (c K : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ η0 > 0, η0 ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 40 ∧
      ∀ η ∈ Ioc 0 η0,
        K * (η / (40 * (n : ℝ))) ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 4 ∧
        2 - c ^ 2 * (c ^ 2 + 1) - K * (η / (40 * (n : ℝ))) ≥
          (2 - c ^ 2 * (c ^ 2 + 1)) / 2 + (2 - c ^ 2 * (c ^ 2 + 1)) / 4 := by
  let δ := 2 - c ^ 2 * (c ^ 2 + 1)
  have hδ : 0 < δ := (o2J2_positiveGap n hn c hc).2.2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hK : 0 < max K 0 + 1 := by have := le_max_right K 0; linarith
  refine ⟨min (δ / 40) (10 * n * δ / (max K 0 + 1)),
    lt_min (by positivity) (by positivity), min_le_left _ _, ?_⟩
  intro η hη
  have hη0 : 0 ≤ η := hη.1.le
  have hηle : η ≤ 10 * n * δ / (max K 0 + 1) :=
    hη.2.trans (min_le_right _ _)
  have hmul : (max K 0 + 1) * η ≤ 10 * n * δ := by
    have h := (le_div_iff₀ hK).mp hηle
    nlinarith
  have hKη : K * η ≤ 10 * n * δ := by
    have h := mul_le_mul_of_nonneg_right (le_max_left K 0) hη0
    nlinarith
  have hbound : K * (η / (40 * (n : ℝ))) ≤ δ / 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 40 * (n : ℝ))).mpr
    convert hKη using 1 <;> ring
  exact ⟨hbound, by dsimp only [δ] at *; linarith⟩

end CriticalCollapse.O2Chain
