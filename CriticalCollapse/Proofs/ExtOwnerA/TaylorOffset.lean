module

public import CriticalCollapse.Proofs.P5a288.Pointwise

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph nodes P5IMP-A3/A4: the source Taylor increment bound with a
fixed offset in every coefficient's weight, used for the u derivative. -/
theorem taylor_increment_weight_offset (k : ℕ) (c : ℕ → ℝ) {i : ℕ}
    {x w e H V : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hw : 0 ≤ w) (hH : 0 ≤ H)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ k → |c j| ≤ H*x^((j:ℝ)*w+e))
    (hV : V ∈ Icc 0 1) :
    |iteratedDeriv i (Ode.taylorPoly k c) V-iteratedDeriv i (Ode.taylorPoly k c) 0| ≤
      (k+1)*H*V*x^(((i:ℝ)+1)*w+e) := by
  have he (j : ℕ) : (H*x^e)*x^((j:ℝ)*w) = H*x^((j:ℝ)*w+e) := by
    rw [mul_assoc,← Real.rpow_add hx]
    congr 2
    ring
  have hh := P52gData.iteratedTaylor_increment_bound k c (m := i) hx hx1 hw
    (show 0 ≤ H*x^e by positivity) (by intro j hj hjk; rw [he]; exact hc j hj hjk) hV
  apply hh.trans_eq
  rw [show (k+1)*(H*x^e)*x^(((i:ℝ)+1)*w)*V =
    (k+1)*H*V*(x^e*x^(((i:ℝ)+1)*w)) by ring,← Real.rpow_add hx]
  congr 2
  ring

end CriticalCollapse.ExtOwnerA
