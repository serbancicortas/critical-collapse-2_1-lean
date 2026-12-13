module

public import CriticalCollapse.Proofs.EpsChainB.Exponents

@[expose] public section
namespace CriticalCollapse.EpsChainB

/-- Graph node P:region-ii-epsilon-part-1-proposition#c1-difference-double-null,
II-F-CLOSE §§3.5, 4.5: all exponent margins used to pass from the
strengthened IIF conclusions to the three printed C1 displays. -/
theorem c1Exponent_margins {n : ℕ} (hn : 4 ≤ n) {c η : ℝ}
    (hc : c^2 = 1-1/(2*(n : ℝ))) (hη : 0 ≤ η) :
    let θ := η/(40*(n : ℝ))
    θ ≤ η ∧ 2*θ ≤ η ∧
      1-c^2*(c^2+1)-η ≤ (c^2-1)/2-2*θ := by
  intro θ
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hi : 1/(2*(n : ℝ)) ≤ 1/8 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have ha : (7/8 : ℝ) ≤ c^2 := by linarith [hc]
  have ht : 2*θ ≤ η := by
    dsimp [θ]
    have hh : η/(40*(n : ℝ)) ≤ η/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg hη (show 0 ≤ (n : ℝ)-4 by linarith)]
    linarith
  refine ⟨?_, ht, ?_⟩
  · dsimp [θ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hη (show 0 ≤ (n : ℝ)-4 by linarith)]
  · nlinarith [sq_nonneg (c^2-7/8)]

/-- Graph node P:region-ii-epsilon-part-1-proposition#c1-difference-double-null,
the source power weakening for a linear epsilon bound. -/
theorem linearWeight_weaken {x p q C ε : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hpq : p ≤ q) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    C*ε*x^q ≤ C*ε*x^p := by
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hx hx1 hpq) (mul_nonneg hC hε)

end CriticalCollapse.EpsChainB
