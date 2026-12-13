module

public import CriticalCollapse.Proofs.AxcK3.Carriers

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set MeasureTheory

namespace Radius

variable {η a b κ : ℝ} (R : Radius η a b κ)

include R

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 L.250): the closed
quadrant has unique within-domain derivatives. -/
theorem uniqueDiff : UniqueDiffOn ℝ (quadrant η) :=
  (uniqueDiffOn_Icc R.eta_pos).prod (uniqueDiffOn_Icc R.eta_pos)

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 L.250): `A` is continuous
on the closed quadrant, including its edges. -/
theorem continuous_A : ContinuousOn (radiusA η R.r) (quadrant η) := by
  exact (R.regular.continuousOn_fderivWithin R.uniqueDiff (by norm_num)).clm_apply
    continuousOn_const

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 L.250): `B` is continuous
on the closed quadrant. -/
theorem continuous_B : ContinuousOn (radiusB η R.r) (quadrant η) := by
  exact (R.regular.continuousOn_fderivWithin R.uniqueDiff (by norm_num)).clm_apply
    continuousOn_const

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 L.258): the derivative
of a horizontal section is the frozen first-coordinate within derivative. -/
theorem hasDerivWithinAt_x {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    HasDerivWithinAt (fun t => R.r (t, y)) (radiusB η R.r (x, y)) (Icc 0 η) x := by
  have hd := (R.regular.differentiableOn (by norm_num) (x, y) ⟨hx, hy⟩).hasFDerivWithinAt
  apply hd.comp_hasDerivWithinAt (f := fun t : ℝ => (t, y)) x
  · exact (hasDerivWithinAt_id x (Icc 0 η)).prodMk
      (hasDerivWithinAt_const x (Icc 0 η) y)
  · exact fun t ht => ⟨ht, hy⟩

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 L.258): the derivative
of a vertical section is the frozen second-coordinate within derivative. -/
theorem hasDerivWithinAt_y {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    HasDerivWithinAt (fun t => R.r (x, t)) (radiusA η R.r (x, y)) (Icc 0 η) y := by
  have hd := (R.regular.differentiableOn (by norm_num) (x, y) ⟨hx, hy⟩).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt y
    ((hasDerivWithinAt_const y (Icc 0 η) x).prodMk (hasDerivWithinAt_id y (Icc 0 η)))
    (fun t ht => ⟨hx, ht⟩)

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 L.258): horizontal FTC
on every subinterval of the quadrant. -/
theorem integral_B {l u y : ℝ} (hl : l ∈ Icc 0 η) (hu : u ∈ Icc 0 η)
    (hlu : l ≤ u) (hy : y ∈ Icc 0 η) :
    ∫ t in l..u, radiusB η R.r (t, y) = R.r (u, y) - R.r (l, y) := by
  have hm : MapsTo (fun t : ℝ => (t, y)) (Icc l u) (quadrant η) :=
    fun t ht => ⟨⟨hl.1.trans ht.1, ht.2.trans hu.2⟩, hy⟩
  have hc := R.regular.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hm
  have hbc := R.continuous_B.comp
    (continuous_id.prodMk continuous_const).continuousOn hm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu hc
  · intro t ht
    have htη : t ∈ Ioo 0 η := ⟨hl.1.trans_lt ht.1, ht.2.trans_le hu.2⟩
    exact (R.hasDerivWithinAt_x ⟨htη.1.le, htη.2.le⟩ hy).hasDerivAt
      (Icc_mem_nhds htη.1 htη.2)
  · exact hbc.intervalIntegrable_of_Icc hlu

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 L.258): vertical FTC
on every subinterval of the quadrant. -/
theorem integral_A {l u x : ℝ} (hl : l ∈ Icc 0 η) (hu : u ∈ Icc 0 η)
    (hlu : l ≤ u) (hx : x ∈ Icc 0 η) :
    ∫ t in l..u, radiusA η R.r (x, t) = R.r (x, u) - R.r (x, l) := by
  have hm : MapsTo (fun t : ℝ => (x, t)) (Icc l u) (quadrant η) :=
    fun t ht => ⟨hx, ⟨hl.1.trans ht.1, ht.2.trans hu.2⟩⟩
  have hc := R.regular.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hm
  have hac := R.continuous_A.comp
    (continuous_const.prodMk continuous_id).continuousOn hm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu hc
  · intro t ht
    have htη : t ∈ Ioo 0 η := ⟨hl.1.trans_lt ht.1, ht.2.trans_le hu.2⟩
    exact (R.hasDerivWithinAt_y hx ⟨htη.1.le, htη.2.le⟩).hasDerivAt
      (Icc_mem_nhds htη.1 htη.2)
  · exact hac.intervalIntegrable_of_Icc hlu

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 (G2), L.254):
horizontal increments obey the two-sided slope bounds. -/
theorem increment_x {l u y : ℝ} (hl : l ∈ Icc 0 η) (hu : u ∈ Icc 0 η)
    (hlu : l ≤ u) (hy : y ∈ Icc 0 η) :
    (1 - κ) * b * (u - l) ≤ R.r (u, y) - R.r (l, y) ∧
      R.r (u, y) - R.r (l, y) ≤ (1 + κ) * b * (u - l) := by
  have hc := R.continuous_B.comp
    (continuous_id.prodMk continuous_const).continuousOn
    (show MapsTo (fun t : ℝ => (t, y)) (Icc l u) (quadrant η) from
      fun t ht => ⟨⟨hl.1.trans ht.1, ht.2.trans hu.2⟩, hy⟩)
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hlu
  rw [← R.integral_B hl hu hlu hy]
  constructor
  · have hh := intervalIntegral.integral_mono_on hlu
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 - κ) * b) volume l u)
      hi (fun t ht => (R.bound_B (t, y)
        ⟨⟨hl.1.trans ht.1, ht.2.trans hu.2⟩, hy⟩).1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, Function.comp_apply, id_eq] at hh
    nlinarith [hh]
  · have hh := intervalIntegral.integral_mono_on hlu hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 + κ) * b) volume l u)
      (fun t ht => (R.bound_B (t, y)
        ⟨⟨hl.1.trans ht.1, ht.2.trans hu.2⟩, hy⟩).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul, Function.comp_apply, id_eq] at hh
    nlinarith [hh]

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 (G2), L.254):
vertical increments obey the two-sided slope bounds. -/
theorem increment_y {l u x : ℝ} (hl : l ∈ Icc 0 η) (hu : u ∈ Icc 0 η)
    (hlu : l ≤ u) (hx : x ∈ Icc 0 η) :
    (1 - κ) * a * (u - l) ≤ R.r (x, u) - R.r (x, l) ∧
      R.r (x, u) - R.r (x, l) ≤ (1 + κ) * a * (u - l) := by
  have hc := R.continuous_A.comp
    (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun t : ℝ => (x, t)) (Icc l u) (quadrant η) from
      fun t ht => ⟨hx, ⟨hl.1.trans ht.1, ht.2.trans hu.2⟩⟩)
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hlu
  rw [← R.integral_A hl hu hlu hx]
  constructor
  · have hh := intervalIntegral.integral_mono_on hlu
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 - κ) * a) volume l u)
      hi (fun t ht => (R.bound_A (x, t)
        ⟨hx, ⟨hl.1.trans ht.1, ht.2.trans hu.2⟩⟩).1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, Function.comp_apply, id_eq] at hh
    nlinarith [hh]
  · have hh := intervalIntegral.integral_mono_on hlu hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 + κ) * a) volume l u)
      (fun t ht => (R.bound_A (x, t)
        ⟨hx, ⟨hl.1.trans ht.1, ht.2.trans hu.2⟩⟩).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul, Function.comp_apply, id_eq] at hh
    nlinarith [hh]

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 (G1), L.253): the radius
is comparable to `ℓ = bx + ay` on the entire quadrant. -/
theorem linear_bounds {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    (1 - κ) * (b * x + a * y) ≤ R.r (x, y) ∧
      R.r (x, y) ≤ (1 + κ) * (b * x + a * y) := by
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, R.eta_pos.le⟩
  have h₁ := R.increment_x h0 hx hx.1 h0
  have h₂ := R.increment_y h0 hy hy.1 hx
  rw [R.corner] at h₁
  constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 (G1), L.253): the radius
is nonnegative everywhere on the quadrant. -/
theorem nonneg {z : ℝ × ℝ} (hz : z ∈ quadrant η) : 0 ≤ R.r z := by
  have h := (R.linear_bounds hz.1 hz.2).1
  have hk : 0 ≤ 1 - κ := by linarith [R.kappa_le_half]
  exact (mul_nonneg hk (add_nonneg (mul_nonneg R.b_pos.le hz.1.1)
    (mul_nonneg R.a_pos.le hz.2.1))).trans h

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 (G1), L.253): the radius
is strictly positive away from the corner. -/
theorem pos {z : ℝ × ℝ} (hz : z ∈ quadrant η) (hz0 : z ≠ (0, 0)) : 0 < R.r z := by
  have h := (R.linear_bounds hz.1 hz.2).1
  have hk : 0 < 1 - κ := by linarith [R.kappa_le_half]
  have hl : 0 < b * z.1 + a * z.2 := by
    have hn : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
      by_contra! hn
      exact hz0 (Prod.ext hn.1 hn.2)
    rcases hn with hn | hn
    · exact add_pos_of_pos_of_nonneg (mul_pos R.b_pos (lt_of_le_of_ne hz.1.1 (Ne.symm hn)))
        (mul_nonneg R.a_pos.le hz.2.1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg R.b_pos.le hz.1.1)
        (mul_pos R.a_pos (lt_of_le_of_ne hz.2.1 (Ne.symm hn)))
  exact (mul_pos hk hl).trans_le h

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 (G3), L.255): the radius
on either initial edge is at most its value at an interior point. -/
theorem edge_le {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    R.r (0, y) ≤ R.r (x, y) ∧ R.r (x, 0) ≤ R.r (x, y) := by
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, R.eta_pos.le⟩
  have h₁ := (R.increment_x h0 hx hx.1 hy).1
  have h₂ := (R.increment_y h0 hy hy.1 hx).1
  have hk : 0 ≤ 1 - κ := by linarith [R.kappa_le_half]
  constructor
  · linarith [mul_nonneg (mul_nonneg hk R.b_pos.le) hx.1]
  · linarith [mul_nonneg (mul_nonneg hk R.a_pos.le) hy.1]

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 L.250): both derivative
coefficients are strictly positive, including on the boundary. -/
theorem coefficients_pos {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    0 < radiusA η R.r z ∧ 0 < radiusB η R.r z := by
  have hk : 0 < 1 - κ := by linarith [R.kappa_le_half]
  exact ⟨(mul_pos hk R.a_pos).trans_le (R.bound_A z hz).1,
    (mul_pos hk R.b_pos).trans_le (R.bound_B z hz).1⟩

/-- Graph node GT-AXC#geometry (CTMAIN-ORDER §B.3 (G4), L.256): the
coefficient ratios have the stated bounds without an equal-slope assumption. -/
theorem ratios_le {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusA η R.r z / radiusB η R.r z ≤ AxcK.axcRho κ * a / b ∧
      radiusB η R.r z / radiusA η R.r z ≤ AxcK.axcRho κ * b / a := by
  have hk : 0 < 1 - κ := by linarith [R.kappa_le_half]
  have hp := R.coefficients_pos hz
  constructor
  · calc
      radiusA η R.r z / radiusB η R.r z ≤ ((1 + κ) * a) / ((1 - κ) * b) :=
        div_le_div₀ (hp.1.le.trans (R.bound_A z hz).2) (R.bound_A z hz).2 (mul_pos hk R.b_pos) (R.bound_B z hz).1
      _ = AxcK.axcRho κ * a / b := by unfold AxcK.axcRho; field_simp
  · calc
      radiusB η R.r z / radiusA η R.r z ≤ ((1 + κ) * b) / ((1 - κ) * a) :=
        div_le_div₀ (hp.2.le.trans (R.bound_B z hz).2) (R.bound_B z hz).2 (mul_pos hk R.a_pos) (R.bound_A z hz).1
      _ = AxcK.axcRho κ * b / a := by unfold AxcK.axcRho; field_simp

end Radius
end CriticalCollapse.AxcK3Verified
