module

public import CriticalCollapse.Proofs.AxcLip.GeometryEstimates

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set Real AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T2b, L.315):
the elementary anisotropic kernel inequality used in the source estimate. -/
theorem anisotropic_kernel_le {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 ≤ y) :
    x * y / ((b * x + a * y) * Real.sqrt (b * x + a * y)) ≤
      Real.sqrt x / (a * Real.sqrt b) := by
  let l := b * x + a * y
  have hl : 0 < l := add_pos_of_pos_of_nonneg (mul_pos hb hx) (mul_nonneg ha.le hy)
  have hlx : b * x ≤ l := by dsimp [l]; nlinarith [mul_nonneg ha.le hy]
  have hly : a * y ≤ l := by dsimp [l]; nlinarith [mul_pos hb hx]
  have hsx : Real.sqrt b * Real.sqrt x ≤ Real.sqrt l := by
    rw [← Real.sqrt_mul hb.le]
    exact Real.sqrt_le_sqrt hlx
  have hp := mul_le_mul hly hsx (by positivity : 0 ≤ Real.sqrt b * Real.sqrt x) hl.le
  have hp' := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg x)
  apply (div_le_div_iff₀ (by positivity : 0 < l * Real.sqrt l) (by positivity : 0 < a * Real.sqrt b)).2
  have heq : Real.sqrt x * (a * y * (Real.sqrt b * Real.sqrt x)) = x * y * (a * Real.sqrt b) := by
    calc
      _ = a * y * Real.sqrt b * (Real.sqrt x * Real.sqrt x) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hx.le]; ring
  rw [heq] at hp'
  exact hp'

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T2b, L.315):
the actual 1/50 geometry gives a rational 3/4 lower square-root bound. -/
theorem radius_sqrt_three_quarters {η a b : ℝ} (R : Radius η a b (1 / 50))
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    (3 / 4) * Real.sqrt (b * z.1 + a * z.2) ≤ Real.sqrt (R.r z) := by
  have hl0 : 0 ≤ b * z.1 + a * z.2 :=
    add_nonneg (mul_nonneg R.b_pos.le hz.1.1) (mul_nonneg R.a_pos.le hz.2.1)
  have h := (R.linear_bounds hz.1 hz.2).1
  have hs := Real.sq_sqrt hl0
  have hr := Real.sq_sqrt (R.nonneg hz)
  have hroot := Real.sqrt_nonneg (R.r z)
  have hleft : 0 ≤ (3 / 4) * Real.sqrt (b * z.1 + a * z.2) := by positivity
  nlinarith [sq_nonneg ((3 / 4) * Real.sqrt (b * z.1 + a * z.2) - Real.sqrt (R.r z))]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T2b, L.315):
the inverse-square-root kernel difference is bounded by the anisotropic
linear-radius kernel, with no slope-imbalance factor. -/
theorem radius_inverse_sqrt_linear_bound {η a b d : ℝ}
    (R S : Radius η a b (1 / 50)) (_hd : 0 ≤ d)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) (hn : z ≠ (0, 0))
    (hΔ : |R.r z - S.r z| ≤ z.1 * z.2 * d) :
    |(Real.sqrt (R.r z))⁻¹ - (Real.sqrt (S.r z))⁻¹| ≤
      z.1 * z.2 * d / ((b * z.1 + a * z.2) * Real.sqrt (b * z.1 + a * z.2)) := by
  let l := b * z.1 + a * z.2
  let t := min (R.r z) (S.r z)
  have ht : 0 < t := lt_min (R.pos hz hn) (S.pos hz hn)
  have hl : 0 < l := by
    have h := (R.linear_bounds hz.1 hz.2).2
    have hr := R.pos hz hn
    dsimp [l]
    nlinarith
  have htl : (3 / 4) * l ≤ t := by
    have hr := (R.linear_bounds hz.1 hz.2).1
    have hs := (S.linear_bounds hz.1 hz.2).1
    exact le_min (by dsimp [l]; nlinarith) (by dsimp [l]; nlinarith)
  have hroot : (3 / 4) * Real.sqrt l ≤ Real.sqrt t := by
    rcases le_total (R.r z) (S.r z) with h | h
    · simpa only [t, min_eq_left h] using radius_sqrt_three_quarters R hz
    · simpa only [t, min_eq_right h] using radius_sqrt_three_quarters S hz
  have hprod := mul_le_mul htl hroot (by positivity : 0 ≤ (3 / 4) * Real.sqrt l) ht.le
  have hden : l * Real.sqrt l ≤ 2 * t * Real.sqrt t := by
    nlinarith [mul_pos hl (Real.sqrt_pos.mpr hl)]
  calc
    _ ≤ |R.r z - S.r z| / (2 * t * Real.sqrt t) :=
      inverse_sqrt_difference_le ht (min_le_left _ _) (min_le_right _ _)
    _ ≤ |R.r z - S.r z| / (l * Real.sqrt l) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    _ ≤ z.1 * z.2 * d / (l * Real.sqrt l) :=
      div_le_div_of_nonneg_right hΔ (by positivity)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T2b, L.315):
the radius-difference part of the horizontal kernel is dominated by a
multiple of sqrt(x), with no gamma factor. -/
theorem transport_T2b_kernel_bound {η a b M d x y : ℝ}
    (R S : Radius η a b (1 / 50)) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : x ∈ Icc 0 η) (hx0 : 0 < x) (hy : y ∈ Icc 0 η)
    {p : ℝ} (hp : |p| ≤ M)
    (hΔ : |R.r (x, y) - S.r (x, y)| ≤ x * y * d) :
    radiusA η S.r (x, y) * |p| / 2 *
      |(Real.sqrt (R.r (x, y)))⁻¹ - (Real.sqrt (S.r (x, y)))⁻¹| ≤
        (9 / 16) * M * d / Real.sqrt b * Real.sqrt x := by
  have ha : 0 < a := R.a_pos
  have hb : 0 < b := R.b_pos
  have hw : (x, y) ∈ quadrant η := ⟨hx, hy⟩
  have hn : (x, y) ≠ (0, 0) := fun he => hx0.ne' (congrArg Prod.fst he)
  have hinv := radius_inverse_sqrt_linear_bound R S hd hw hn hΔ
  have hani := anisotropic_kernel_le R.a_pos R.b_pos hx0 hy.1
  have hani' := mul_le_mul_of_nonneg_left hani hd
  have hinv' : |(Real.sqrt (R.r (x, y)))⁻¹ - (Real.sqrt (S.r (x, y)))⁻¹| ≤
      d * Real.sqrt x / (a * Real.sqrt b) := by
    exact hinv.trans (by convert hani' using 1 <;> ring)
  have hA : radiusA η S.r (x, y) ≤ (9 / 8) * a := by
    nlinarith [(S.bound_A _ hw).2, S.a_pos]
  have hnum : radiusA η S.r (x, y) * |p| / 2 ≤ (9 / 16) * a * M := by
    have h := mul_le_mul hA hp (abs_nonneg _) (by positivity : 0 ≤ (9 / 8) * a)
    nlinarith
  calc
    _ ≤ ((9 / 16) * a * M) * (d * Real.sqrt x / (a * Real.sqrt b)) :=
      mul_le_mul hnum hinv' (abs_nonneg _) (by positivity)
    _ = (9 / 16) * M * d / Real.sqrt b * Real.sqrt x := by field_simp

end CriticalCollapse.AxcLip
