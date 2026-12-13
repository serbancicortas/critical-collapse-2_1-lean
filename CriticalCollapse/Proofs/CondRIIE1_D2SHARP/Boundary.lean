module

public import CriticalCollapse.Proofs.RiiEps.RetainedCharacteristic

@[expose] public section

namespace CriticalCollapse.Cond

open RiiEps

/-- The terminal datum with the outgoing-radius ratio from the target interface. -/
theorem d2sharp_terminal {n B Cw loss : ℝ}
    (hn : 4 ≤ n) (hB : 0 < B) (hCw : 0 < Cw) (hloss : 0 ≤ loss) :
    let a := 1-1/(2*n)
    let β := (a+2)/(2*n)
    let q := a^2+5*a/2+1+loss
    loss ≤ β →
    ∃ C > 0, ∀ x y b e R d z : ℝ,
      0 < x → x ≤ 1 → 0 < y → y ≤ 1 → 0 < b → 0 ≤ e →
      y ≤ Cw*b^β → y ≤ Cw*x^β →
      R ≤ B^2*(b/x) → 0 ≤ d →
      d ≤ B*y^(2*n-1)/(x^(a+2)+y^(2*n-1)) →
      |z| ≤ B*e*b^(-q-1/2) →
      |(Real.sqrt R*d^2)*z| ≤ C*e*(y*x^(-(25/4 : ℝ))) := by
  intro a β q hloss'
  let A := B^3
  let C := A*B*Cw^(q/β)*Cw^(n-3)
  refine ⟨C,by dsimp [C,A]; positivity,?_⟩
  intro x y b e R d z hx hx1 hy hy1 hb he hYb hYx hR hd hdY hz
  let X := x^(a+2)
  let Y := y^(2*n-1)
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hY : 0 ≤ Y := Real.rpow_nonneg hy.le _
  have hd' : d ≤ B*Y/X := hdY.trans
    (div_le_div_of_nonneg_left (by positivity) hX (le_add_of_nonneg_right hY))
  have hr : Real.sqrt (B^2*(b/x)) = B*(b^(1/2 : ℝ)*x^(-(1/2 : ℝ))) := by
    rw [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB.le,Real.sqrt_eq_rpow,
      Real.div_rpow hb.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hy2 : Y^2 = y^(4*n-2) := by
    dsimp only [Y]
    rw [← Real.rpow_natCast,← Real.rpow_mul hy.le]
    congr 1
    norm_num
    ring
  have hx2 : x^(-(1/2 : ℝ))/X^2 = x^(-2*a-9/2) := by
    dsimp only [X]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,← Real.rpow_sub hx]
    congr 1
    norm_num
    ring
  have hK : |Real.sqrt R*d^2| ≤ A*b^(1/2 : ℝ)*(y^(4*n-2)*x^(-2*a-9/2)) := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ Real.sqrt (B^2*(b/x))*(B*Y/X)^2 :=
        mul_le_mul (Real.sqrt_le_sqrt hR) (pow_le_pow_left₀ hd hd' 2)
          (sq_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [hr, div_pow, mul_pow, hy2, ← hx2]
        dsimp [A]
        ring
  have hbnd := retained_matching_boundary_bound (n := n) (C := Cw) (K := A) (B := B)
    hn hx hy hy1 hb he hloss hCw (by dsimp [A]; positivity) hB.le
    hloss' hYb hK hz
  have hwidth := retained_matching_boundary_width hn hx hx1 hy hCw hYx
  calc
    _ ≤ A*B*Cw^(q/β)*e*(y^(n-2)*x^(-2*a-9/2)) := hbnd.trans_eq (by ring)
    _ ≤ A*B*Cw^(q/β)*e*(Cw^(n-3)*y*x^(-(25/4 : ℝ))) :=
      mul_le_mul_of_nonneg_left hwidth (by positivity)
    _ = _ := by dsimp [C]; ring

end CriticalCollapse.Cond
