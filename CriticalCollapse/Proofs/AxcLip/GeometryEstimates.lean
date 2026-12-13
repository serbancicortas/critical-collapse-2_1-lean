module

public import CriticalCollapse.Proofs.AxcLip.Kernel
public import CriticalCollapse.Proofs.AxcK3.LemmaK

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory Real AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the kappa=1/50 geometry implies the coarser half-linear lower bound. -/
theorem radius_half_linear {η a b : ℝ} (R : Radius η a b (1 / 50))
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    (b * z.1 + a * z.2) / 2 ≤ R.r z := by
  have hl := (R.linear_bounds hz.1 hz.2).1
  have h0 : 0 ≤ b * z.1 + a * z.2 := by
    exact add_nonneg (mul_nonneg R.b_pos.le hz.1.1) (mul_nonneg R.a_pos.le hz.2.1)
  nlinarith

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T1, L.313,
review C-2): two radii with the same reference slopes are comparable.
The rational factor 36/25 provides a convenient square-root bound 6/5. -/
theorem radius_comparable {η a b : ℝ} (R S : Radius η a b (1 / 50))
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    R.r z ≤ (36 / 25) * S.r z := by
  have hr := (R.linear_bounds hz.1 hz.2).2
  have hs := (S.linear_bounds hz.1 hz.2).1
  have h0 : 0 ≤ b * z.1 + a * z.2 := by
    exact add_nonneg (mul_nonneg R.b_pos.le hz.1.1) (mul_nonneg R.a_pos.le hz.2.1)
  nlinarith

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.310):
the radius difference from an area bound has uniform relative size. -/
theorem radius_difference_relative {η a b m d : ℝ} (R S : Radius η a b (1 / 50))
    (hm : 0 < m) (hmb : m ≤ b) (hd : 0 ≤ d)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η)
    (hΔ : |R.r z - S.r z| ≤ z.1 * z.2 * d) :
    |R.r z - S.r z| ≤ 2 * (η * d / m) * min (R.r z) (S.r z) := by
  have hlinear : (b * z.1 + a * z.2) / 2 ≤ min (R.r z) (S.r z) :=
    le_min (radius_half_linear R hz) (radius_half_linear S hz)
  have harea : m * (z.1 * z.2) ≤ η * (b * z.1 + a * z.2) := by
    calc
      m * (z.1 * z.2) ≤ b * (z.1 * z.2) :=
        mul_le_mul_of_nonneg_right hmb (mul_nonneg hz.1.1 hz.2.1)
      _ = (b * z.1) * z.2 := by ring
      _ ≤ (b * z.1) * η := mul_le_mul_of_nonneg_left hz.2.2 (mul_nonneg R.b_pos.le hz.1.1)
      _ ≤ η * (b * z.1 + a * z.2) := by
        nlinarith [mul_nonneg R.eta_pos.le (mul_nonneg R.a_pos.le hz.2.1)]
  have h1 := mul_le_mul_of_nonneg_left hlinear R.eta_pos.le
  have h2 := mul_le_mul_of_nonneg_right harea hd
  have h3 := mul_le_mul_of_nonneg_right h1 hd
  apply (mul_le_mul_iff_right₀ hm).mp
  have he : (2 * (η * d / m) * min (R.r z) (S.r z)) * m =
      2 * η * min (R.r z) (S.r z) * d := by field_simp
  have h4 := mul_le_mul_of_nonneg_left hΔ hm.le
  nlinarith

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 T1/T2b, L.313-L.315):
the inverse-square-root difference, multiplied by either radius square
root, is at most 6/5 of the half-relative radius difference. -/
theorem radius_inverse_sqrt_relative {η a b δ : ℝ} (R S : Radius η a b (1 / 50))
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) (hn : z ≠ (0, 0))
    (_hδ : 0 ≤ δ) (hΔ : |R.r z - S.r z| ≤ 2 * δ * min (R.r z) (S.r z)) :
    Real.sqrt (R.r z) * |(Real.sqrt (R.r z))⁻¹ - (Real.sqrt (S.r z))⁻¹| ≤
      (6 / 5) * δ := by
  let t := min (R.r z) (S.r z)
  have ht : 0 < t := lt_min (R.pos hz hn) (S.pos hz hn)
  have hcomp : R.r z ≤ (36 / 25) * t := by
    rcases le_total (R.r z) (S.r z) with h | h
    · simp only [t, min_eq_left h]
      nlinarith [R.nonneg hz]
    · simpa only [t, min_eq_right h] using radius_comparable R S hz
  have hroot : Real.sqrt (R.r z) ≤ (6 / 5) * Real.sqrt t := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ht.le]
  have h1 := mul_le_mul_of_nonneg_left
    (inverse_sqrt_difference_le ht (min_le_left _ _) (min_le_right _ _))
    (Real.sqrt_nonneg (R.r z))
  have h2 := mul_le_mul_of_nonneg_right hroot
    (div_nonneg (abs_nonneg (R.r z - S.r z)) (by positivity : 0 ≤ 2 * t * Real.sqrt t))
  have h3 := div_le_div_of_nonneg_right hΔ (by positivity : 0 ≤ 2 * t * Real.sqrt t)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (6 / 5) * Real.sqrt t)
  have he : (6 / 5 * Real.sqrt t) * (2 * δ * t / (2 * t * Real.sqrt t)) =
      (6 / 5) * δ := by field_simp
  exact (h1.trans h2).trans (h4.trans_eq he)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 E, L.312):
edge data cancel the square-root singularity in the actual geometric pair. -/
theorem radius_edge_difference {η a b m d E e p : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hmb : m ≤ b)
    (hd : 0 ≤ d) (hE : 0 ≤ E) (hp : |p| ≤ E)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) (hn : z ≠ (0, 0))
    (heR : e ≤ R.r z) (heS : e ≤ S.r z)
    (hΔ : |R.r z - S.r z| ≤ z.1 * z.2 * d) :
    |Real.sqrt e * p * ((Real.sqrt (R.r z))⁻¹ - (Real.sqrt (S.r z))⁻¹)| ≤
      E * η * d / m := by
  let t := min (R.r z) (S.r z)
  have ht : 0 < t := lt_min (R.pos hz hn) (S.pos hz hn)
  have hi := edge_weight_difference_le ht (min_le_left _ _) (min_le_right _ _) (le_min heR heS)
  have hΔ' := radius_difference_relative R S hm hmb hd hz hΔ
  have hdiv : |R.r z - S.r z| / (2 * t) ≤ η * d / m := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
    nlinarith [hΔ']
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg e)]
  calc
    Real.sqrt e * |p| * |(Real.sqrt (R.r z))⁻¹ - (Real.sqrt (S.r z))⁻¹| =
        |p| * (Real.sqrt e * |(Real.sqrt (R.r z))⁻¹ - (Real.sqrt (S.r z))⁻¹|) := by ring
    _ ≤ E * (η * d / m) := mul_le_mul hp (hi.trans hdiv)
      (by positivity) hE
    _ = E * η * d / m := by ring

end CriticalCollapse.AxcLip
