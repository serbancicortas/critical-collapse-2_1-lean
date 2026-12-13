module

public import CriticalCollapse.Proofs.O2Chain.D2MatchingSegment

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set O2Chain

set_option autoImplicit false

/-- The boundary monomial in the audited interface retains the stated
outgoing exponent and gives the endpoint estimate at the printed strength. -/
theorem boundaryEstimate
    (n : ℕ) (hn : 4 ≤ n) (c η k B : ℝ)
    (hc : c^2 = 1 - 1 / (2 * (n : ℝ)))
    (hη : η ∈ Ioc 0 ((2 - c^2 * (c^2 + 1)) / 40))
    (hk : 0 < k) (hB : 0 < B) :
    let θ := η / (40 * (n : ℝ))
    let loss := 4 * (c^2 + 1) * θ
    let β := 2 - c^2 * (c^2 + 1)
    ((29 / 10 : ℝ) ≤ 4 * (n : ℝ) - 2 - (c^4 + 5*c^2/2 + 1 + loss) / β) ∧
    ∃ C > 0, ∀ a x y ε R d z : ℝ,
      0 < a → 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → 0 ≤ ε →
      k * y ^ (2 * (n : ℝ) / (c^2 + 2)) ≤ a →
      0 ≤ d → R ≤ B^2 * (a / x) →
      d ≤ B * (y ^ (2 * (n : ℝ) - 1) / (x ^ (c^2 + 2) + y ^ (2 * (n : ℝ) - 1))) →
      |z| ≤ B * ε * a ^ (-(c^4 + 5*c^2/2 + 3/2 + loss)) →
      Real.sqrt R * d ^ 2 * |z| ≤ C * ε * y * x ^ (-(10 : ℝ)) := by
  intro θ loss β
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := o2J2_positiveGap n hn c hc
  have hθ : 0 ≤ θ := div_nonneg hη.1.le (by positivity)
  have hloss : 0 ≤ loss := by dsimp [loss]; positivity
  have hθ40 : θ ≤ η / 40 :=
    div_le_div_of_nonneg_left hη.1.le (by norm_num) (by linarith)
  have hsmall : loss ≤ β / 10 := by
    have hmul := mul_le_mul_of_nonneg_right hq.2.1.le hθ
    dsimp only [loss, β]
    linarith only [hmul, hθ40, hη.2, hη.1]
  have h4 : c^4 = (c^2)^2 := by ring
  have hβ : β = (c^2 + 2) / (2 * (n : ℝ)) := by
    calc
      β = (c^2 + 2) * (1 - c^2) := by dsimp [β]; ring
      _ = _ := by rw [show 1 - c^2 = 1 / (2 * (n : ℝ)) by rw [hc]; ring]; ring
  have hm := o2D2_boundaryExponent_margin (n : ℝ) loss hnR (by
    rw [← hc]
    exact hsmall)
  refine ⟨?_, ?_⟩
  · simpa only [← hc, h4] using hm
  let H := B^2 + B
  obtain ⟨C, hC, HC⟩ := o2D2_boundaryDamping (n : ℝ) loss k H B hnR hk
    (by dsimp [H]; positivity) hB.le hloss (by rw [← hc]; exact hsmall)
  simp only [← hc] at HC
  refine ⟨C, hC, ?_⟩
  intro a x y ε R d z ha hx hx1 hy hy1 he hmatch hd hr hdy hz
  have hX : 0 < x ^ (c^2 + 2) := Real.rpow_pos_of_pos hx _
  have hY : 0 ≤ y ^ (2 * (n : ℝ) - 1) := Real.rpow_nonneg hy.le _
  apply HC a x y ε R d z ha hx hx1 hy hy1 he
  · change k * y ^ (1 / β) ≤ a
    rwa [hβ, one_div_div]
  · exact hd
  · exact hr.trans (mul_le_mul_of_nonneg_right (by dsimp [H]; linarith) (by positivity))
  · rw [mul_div_assoc]
    exact hdy.trans (mul_le_mul (show B ≤ H by dsimp [H]; linarith [sq_nonneg B])
      (div_le_div_of_nonneg_left hY hX (le_add_of_nonneg_right hY))
      (by positivity) (by dsimp [H]; positivity))
  · rw [h4] at hz
    convert hz using 2 <;> congr 1 <;> ring

end CriticalCollapse.Cond.O2D2
