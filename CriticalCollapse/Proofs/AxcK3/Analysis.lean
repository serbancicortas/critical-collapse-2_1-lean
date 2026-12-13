module

public import CriticalCollapse.Proofs.AxcK.LemmaK
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace CriticalCollapse.AxcK3

open Set MeasureTheory

/-- The quadrant `Q_η = [0,η]²` in `(x,y)` coordinates, CTMAIN-ORDER §B.1 L.216
and §B.3 L.250. These are pure analysis coordinates, with `x = u_* - u`. -/
def quadrant (η : ℝ) : Set (ℝ × ℝ) := Icc 0 η ×ˢ Icc 0 η

/-- `A = ∂_y r` within `Q_η`, CTMAIN-ORDER §B.3 L.250. The frozen `partialV`
is the derivative in the second coordinate. -/
noncomputable def radiusA (η : ℝ) (r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialV (quadrant η) r

/-- `B = ∂_x r` within `Q_η`, CTMAIN-ORDER §B.3 L.250. Here the frozen
first-coordinate derivative acts on `(x,y)`, so it represents `-∂_u r`. -/
noncomputable def radiusB (η : ℝ) (r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialU (quadrant η) r

/-- The unfrozen radius hypotheses of Lemma G, CTMAIN-ORDER §B.3 L.250-L.252:
classical `C¹` on the closed quadrant, corner value zero, positive edge slopes,
and the two-sided derivative bounds for `κ ∈ [0,1/2]`. -/
structure Radius (η a b κ : ℝ) where
  r : ℝ × ℝ → ℝ
  eta_pos : 0 < η
  a_pos : 0 < a
  b_pos : 0 < b
  kappa_nonneg : 0 ≤ κ
  kappa_le_half : κ ≤ 1 / 2
  regular : ContDiffOn ℝ 1 r (quadrant η)
  corner : r (0, 0) = 0
  bound_A : ∀ z ∈ quadrant η, (1 - κ) * a ≤ radiusA η r z ∧
    radiusA η r z ≤ (1 + κ) * a
  bound_B : ∀ z ∈ quadrant η, (1 - κ) * b ≤ radiusB η r z ∧
    radiusB η r z ≤ (1 + κ) * b

/-- Bounded Borel measurable fields on the closed quadrant, the bounded-measurable
consumer class in CTMAIN-ORDER §B.4 step 7, L.333-L.339. Measurability is
expressed by the zero representative outside the measurable quadrant. -/
def IsBoundedMeasurableTransportField (η : ℝ) (p : ℝ × ℝ → ℝ) : Prop :=
  Measurable ((quadrant η).indicator p) ∧
    ∃ S : ℝ, ∀ z ∈ quadrant η, |p z| ≤ S

/-- The supremum norm on the quadrant in Lemma K (K1)-(K3),
CTMAIN-ORDER §B.3 L.263-L.265. -/
noncomputable def fieldSup (η : ℝ) (p : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z => |p z|) '' quadrant η)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.263): a bounded field
is bounded pointwise by its quadrant supremum. -/
theorem gtAxc_abs_le_fieldSup {η : ℝ} {p : ℝ × ℝ → ℝ}
    (hp : IsBoundedMeasurableTransportField η p) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    |p z| ≤ fieldSup η p := by
  rcases hp.2 with ⟨S, hS⟩
  apply le_csSup
  · refine ⟨S, ?_⟩
    rintro v ⟨w, hw, rfl⟩
    exact hS w hw
  · exact ⟨z, hz, rfl⟩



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


open Set Real

/-- The supremum `sup(A/B)` in Lemma K (K1), CTMAIN-ORDER §B.3 L.263. -/
noncomputable def ratioQSup (η : ℝ) (r : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z => radiusA η r z / radiusB η r z) '' quadrant η)

/-- The supremum `sup(B/A)` in Lemma K (K1)-(K2), CTMAIN-ORDER §B.3 L.263-L.264. -/
noncomputable def ratioPSup (η : ℝ) (r : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z => radiusB η r z / radiusA η r z) '' quadrant η)

/-- The horizontal section supremum in Lemma K (K1), CTMAIN-ORDER §B.3 L.263. -/
noncomputable def sectionQSup (p : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup ((fun t => |p (t, y)|) '' Icc 0 x)

/-- The vertical section supremum in Lemma K (K1), CTMAIN-ORDER §B.3 L.263. -/
noncomputable def sectionPSup (p : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup ((fun t => |p (x, t)|) '' Icc 0 y)

namespace Radius

variable {η a b κ : ℝ} (R : Radius η a b κ)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
each horizontal coefficient ratio is bounded by its supremum. -/
theorem le_ratioQSup {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusA η R.r z / radiusB η R.r z ≤ ratioQSup η R.r := by
  exact le_csSup ⟨AxcK.axcRho κ * a / b, by
    rintro v ⟨w, hw, rfl⟩
    exact (R.ratios_le hw).1⟩ ⟨z, hz, rfl⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
each vertical coefficient ratio is bounded by its supremum. -/
theorem le_ratioPSup {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusB η R.r z / radiusA η R.r z ≤ ratioPSup η R.r := by
  exact le_csSup ⟨AxcK.axcRho κ * b / a, by
    rintro v ⟨w, hw, rfl⟩
    exact (R.ratios_le hw).2⟩ ⟨z, hz, rfl⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.276):
the horizontal ratio supremum obeys (G4). -/
theorem ratioQSup_le : ratioQSup η R.r ≤ AxcK.axcRho κ * a / b := by
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩, rfl⟩⟩
  · rintro v ⟨w, hw, rfl⟩
    exact (R.ratios_le hw).1

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.276):
the vertical ratio supremum obeys (G4). -/
theorem ratioPSup_le : ratioPSup η R.r ≤ AxcK.axcRho κ * b / a := by
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩, rfl⟩⟩
  · rintro v ⟨w, hw, rfl⟩
    exact (R.ratios_le hw).2

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K3), L.276):
both coefficient-ratio suprema are nonnegative. -/
theorem ratioSup_nonneg : 0 ≤ ratioQSup η R.r ∧ 0 ≤ ratioPSup η R.r := by
  have h0 : (0, 0) ∈ quadrant η := ⟨⟨le_rfl, R.eta_pos.le⟩, ⟨le_rfl, R.eta_pos.le⟩⟩
  have hp := R.coefficients_pos h0
  exact ⟨(div_pos hp.1 hp.2).le.trans (R.le_ratioQSup h0),
    (div_pos hp.2 hp.1).le.trans (R.le_ratioPSup h0)⟩

end Radius

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
the horizontal section supremum bounds every point of the section. -/
theorem gtAxc_le_sectionQSup {η x y : ℝ} {p : ℝ × ℝ → ℝ}
    (hp : IsBoundedMeasurableTransportField η p) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η)
    {t : ℝ} (ht : t ∈ Icc 0 x) : |p (t, y)| ≤ sectionQSup p x y := by
  rcases hp.2 with ⟨S, hS⟩
  exact le_csSup ⟨S, by
    rintro v ⟨w, hw, rfl⟩
    exact hS (w, y) ⟨⟨hw.1, hw.2.trans hx.2⟩, hy⟩⟩ ⟨t, ht, rfl⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
the vertical section supremum bounds every point of the section. -/
theorem gtAxc_le_sectionPSup {η x y : ℝ} {p : ℝ × ℝ → ℝ}
    (hp : IsBoundedMeasurableTransportField η p) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η)
    {t : ℝ} (ht : t ∈ Icc 0 y) : |p (x, t)| ≤ sectionPSup p x y := by
  rcases hp.2 with ⟨S, hS⟩
  exact le_csSup ⟨S, by
    rintro v ⟨w, hw, rfl⟩
    exact hS (x, w) ⟨hx, ⟨hw.1, hw.2.trans hy.2⟩⟩⟩ ⟨t, ht, rfl⟩



open Set MeasureTheory

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.270):
the derivative of a nonnegative square-root profile is integrable, including
at a zero endpoint, and integrates to the endpoint difference. -/
theorem gtAxc_sqrt_weight_integral {L : ℝ} (hL : 0 ≤ L) {R R' : ℝ → ℝ}
    (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t) :
    IntervalIntegrable (fun t => R' t / (2 * Real.sqrt (R t))) volume 0 L ∧
    (∫ t in (0 : ℝ)..L, R' t / (2 * Real.sqrt (R t))) =
      Real.sqrt (R L) - Real.sqrt (R 0) := by
  have hs : ContinuousOn (fun t => Real.sqrt (R t)) (Icc 0 L) := hc.sqrt
  have hsd : ∀ t ∈ Ioo 0 L, HasDerivAt (fun t => Real.sqrt (R t))
      (R' t / (2 * Real.sqrt (R t))) t := by
    intro t ht
    exact (hd t ht).sqrt (ne_of_gt (hR t ht))
  have hi : IntervalIntegrable (fun t => R' t / (2 * Real.sqrt (R t))) volume 0 L := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [uIcc_of_le hL] using hs
    · simpa only [min_eq_left hL, max_eq_right hL] using hsd
    · simpa only [min_eq_left hL, max_eq_right hL] using
        (fun t ht => div_nonneg (hR' t ht) (by positivity) :
          ∀ t ∈ Ioo 0 L, 0 ≤ R' t / (2 * Real.sqrt (R t)))
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hs hsd hi⟩

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.270):
a measurable interior integrand dominated by a multiple of the square-root
derivative converges absolutely and obeys the endpoint-difference estimate. -/
theorem gtAxc_dominated_sqrt_integral {L M : ℝ} (hL : 0 ≤ L) {R R' f : ℝ → ℝ}
    (hc : ContinuousOn R (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt R (R' t) t)
    (hR : ∀ t ∈ Ioo 0 L, 0 < R t)
    (hR' : ∀ t ∈ Ioo 0 L, 0 ≤ R' t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 L)))
    (hb : ∀ t ∈ Ioo 0 L, |f t| ≤ M * (R' t / (2 * Real.sqrt (R t)))) :
    IntervalIntegrable f volume 0 L ∧
      |∫ t in (0 : ℝ)..L, f t| ≤ M * (Real.sqrt (R L) - Real.sqrt (R 0)) := by
  obtain ⟨hi, he⟩ := gtAxc_sqrt_weight_integral hL hc hd hR hR'
  have hiM := hi.const_mul M
  have hif : IntervalIntegrable f volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL]
    have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le hL).1 hiM
    apply hg.mono' hf
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hb t ht
  refine ⟨hif, ?_⟩
  calc
    |∫ t in (0 : ℝ)..L, f t| ≤ ∫ t in (0 : ℝ)..L, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs hL
    _ ≤ ∫ t in (0 : ℝ)..L, M * (R' t / (2 * Real.sqrt (R t))) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hL hif.abs hiM hb
    _ = M * (Real.sqrt (R L) - Real.sqrt (R 0)) := by
      rw [intervalIntegral.integral_const_mul, he]



open Real
open AxcK

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 L.278): the logarithm of
 the coefficient ratio is at most `8κ/3` on the full source interval. -/
theorem gtAxc_logRho_le {κ : ℝ} (hκ : 0 ≤ κ) (hhalf : κ ≤ 1 / 2) :
    Real.log (axcRho κ) ≤ 8 * κ / 3 := by
  have habs : |κ| < 1 := by rw [abs_of_nonneg hκ]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hsq : |κ ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg κ)]; nlinarith
  have hg := (hasSum_geometric_of_abs_lt_one hsq).mul_left (2 * κ)
  have hb : Real.log (1 + κ) - Real.log (1 - κ) ≤
      2 * κ * (1 - κ ^ 2)⁻¹ := by
    apply hasSum_le _ hs hg
    intro n
    have hn : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hn' : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi : 1 / (2 * (n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 hn'
    have hp : κ ^ (2 * n + 1) = κ * (κ ^ 2) ^ n := by ring
    rw [hp]
    nlinarith [mul_nonneg hκ (pow_nonneg (sq_nonneg κ) n)]
  have hd : 0 < 1 - κ ^ 2 := by nlinarith
  have hf : 2 * κ * (1 - κ ^ 2)⁻¹ ≤ 8 * κ / 3 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hκ (show 0 ≤ 1 / 4 - κ ^ 2 by nlinarith)]
  rw [axcRho, Real.log_div (by linarith) (by linarith)]
  exact hb.trans hf

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K4), L.266-L.278):
the exponential estimate holds on the entire interval `[0,1/2]`. -/
theorem gtAxc_lambda_exp_bound {κ : ℝ} (hκ : 0 ≤ κ) (hhalf : κ ≤ 1 / 2) :
    axcLambda κ ≤ Real.exp (20 * κ / 3) * (Real.pi / 2 - 1 + 4 * κ / 3) := by
  have hd : 0 < 1 - κ := by linarith
  have hr : 0 < axcRho κ := div_pos (by linarith) hd
  have hrExp : axcRho κ ≤ Real.exp (8 * κ / 3) :=
    (Real.log_le_iff_le_exp hr).1 (gtAxc_logRho_le hκ hhalf)
  have hs : Real.sqrt (axcRho κ) ≤ Real.exp (4 * κ / 3) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    convert hrExp using 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpow : axcRho κ ^ 2 ≤ Real.exp (16 * κ / 3) := by
    calc
      axcRho κ ^ 2 ≤ Real.exp (8 * κ / 3) ^ 2 := pow_le_pow_left₀ hr.le hrExp 2
      _ = Real.exp (16 * κ / 3) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have htail : Real.exp (4 * κ / 3) - 1 ≤
      (4 * κ / 3) * Real.exp (4 * κ / 3) := by
    have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (4 * κ / 3))
      (Real.exp_pos (4 * κ / 3)).le
    rw [← Real.exp_add] at h
    norm_num at h
    nlinarith
  have hC : 0 ≤ Real.pi / 2 - 1 := by linarith [Real.one_le_pi_div_two]
  have hr1 : 1 ≤ axcRho κ := by
    apply (le_div_iff₀ hd).2
    linarith
  have hs1 : 1 ≤ Real.sqrt (axcRho κ) := by
    simpa using Real.sqrt_le_sqrt hr1
  have hm : axcRho κ ^ 2 * Real.sqrt (axcRho κ) ≤ Real.exp (20 * κ / 3) := by
    calc
      axcRho κ ^ 2 * Real.sqrt (axcRho κ) ≤
          Real.exp (16 * κ / 3) * Real.exp (4 * κ / 3) :=
        mul_le_mul hpow hs (Real.sqrt_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (20 * κ / 3) := by rw [← Real.exp_add]; congr 1; ring
  have ht : axcRho κ ^ 2 * (Real.sqrt (axcRho κ) - 1) ≤
      Real.exp (20 * κ / 3) * (4 * κ / 3) := by
    calc
      axcRho κ ^ 2 * (Real.sqrt (axcRho κ) - 1) ≤
          Real.exp (16 * κ / 3) * ((4 * κ / 3) * Real.exp (4 * κ / 3)) :=
        mul_le_mul hpow (by linarith) (by linarith) (Real.exp_pos _).le
      _ = Real.exp (20 * κ / 3) * (4 * κ / 3) := by
        have he : Real.exp (16 * κ / 3) * Real.exp (4 * κ / 3) =
            Real.exp (20 * κ / 3) := by rw [← Real.exp_add]; congr 1; ring
        linear_combination (4 * κ / 3) * he
  have hmC := mul_le_mul_of_nonneg_right hm hC
  unfold axcLambda
  nlinarith

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K4), L.266):
the two-step factor is increasing on the full source interval. -/
theorem gtAxc_lambda_mono {κ₁ κ₂ : ℝ} (h₁ : 0 ≤ κ₁)
    (h₂ : κ₁ ≤ κ₂) (h₃ : κ₂ ≤ 1 / 2) : axcLambda κ₁ ≤ axcLambda κ₂ := by
  have hd₁ : 0 < 1 - κ₁ := by linarith
  have hd₂ : 0 < 1 - κ₂ := by linarith
  have hr₁ : 1 ≤ axcRho κ₁ := by
    apply (le_div_iff₀ hd₁).2
    linarith
  have hrmono : axcRho κ₁ ≤ axcRho κ₂ := by
    apply (div_le_div_iff₀ hd₁ hd₂).2
    nlinarith
  have hs₁ : 1 ≤ Real.sqrt (axcRho κ₁) := by simpa using Real.sqrt_le_sqrt hr₁
  have hs := Real.sqrt_le_sqrt hrmono
  have hp : axcRho κ₁ ^ 2 ≤ axcRho κ₂ ^ 2 :=
    pow_le_pow_left₀ (by linarith) hrmono 2
  have hc : 0 ≤ Real.sqrt (axcRho κ₁) * (Real.pi / 2) - 1 := by
    nlinarith [Real.one_le_pi_div_two]
  exact mul_le_mul hp (by nlinarith [Real.pi_pos]) hc (by positivity)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K4), L.277): the
improper integral used in (K2), reused from the landed flat-constant proof. -/
theorem gtAxc_kernel_integral :
    ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt (1 + t) - Real.sqrt t) / (2 * (1 + t)) =
      Real.pi / 2 - 1 := Geom2.gtAxc_contractionConstant



open Set MeasureTheory Real

/-- The dimensionless tail kernel of Lemma K, CTMAIN-ORDER §B.3
L.274-L.277. -/
noncomputable def tailKernel (t : ℝ) : ℝ :=
  (Real.sqrt (1 + t) - Real.sqrt t) / (2 * (1 + t))

/-- The universal upper cone envelope after `s = R(y')`,
CTMAIN-ORDER §B.3 L.273-L.274. Real square root already truncates negative
arguments to zero. -/
noncomputable def coneKernel (D s : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - D / s)) / (2 * Real.sqrt s)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
the dimensionless tail kernel is nonnegative. -/
theorem gtAxc_tailKernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ tailKernel t := by
  apply div_nonneg
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  · linarith

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274-L.277):
the landed improper-integral value also guarantees absolute integrability. -/
theorem gtAxc_tailKernel_integrable : IntegrableOn tailKernel (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  have hv : (∫ t in Ioi (0 : ℝ), tailKernel t) = Real.pi / 2 - 1 :=
    Geom2.gtAxc_contractionConstant
  have hp := Real.pi_gt_three
  linarith

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
every finite initial piece of the tail integral is bounded by `C₀`. -/
theorem gtAxc_tailKernel_integral_le {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, tailKernel t) ≤ Real.pi / 2 - 1 := by
  rw [intervalIntegral.integral_of_le hT]
  have hh := setIntegral_mono_set gtAxc_tailKernel_integrable
    (show 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] tailKernel from by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact gtAxc_tailKernel_nonneg ht.le)
    (show Ioc (0 : ℝ) T ≤ᵐ[volume] Ioi 0 from
      Filter.Eventually.of_forall (fun t ht => ht.1))
  exact hh.trans_eq Geom2.gtAxc_contractionConstant

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
the change of scale `s = D(1+t)` produces exactly the dimensionless kernel. -/
theorem gtAxc_coneKernel_scale {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) :
    D * coneKernel D (D * t + D) = Real.sqrt D * tailKernel t := by
  have h1 : 0 < 1 + t := by linarith
  have hD0 : D ≠ 0 := hD.ne'
  have h1' : (1 + t) ≠ 0 := h1.ne'
  have he : 1 - D / (D * t + D) = t / (1 + t) := by field_simp; ring
  have hs : Real.sqrt (D * t + D) = Real.sqrt D * Real.sqrt (1 + t) := by
    rw [show D * t + D = D * (1 + t) by ring, Real.sqrt_mul hD.le]
  unfold coneKernel tailKernel
  rw [he, hs, Real.sqrt_div ht]
  have hsd := Real.sqrt_pos.mpr hD
  have hst := Real.sqrt_pos.mpr h1
  field_simp
  rw [Real.sq_sqrt h1.le, Real.sq_sqrt hD.le]
  ring

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
the scaled tail contributes at most `√D C₀`. -/
theorem gtAxc_coneKernel_tail {D E : ℝ} (hD : 0 < D) (hDE : D ≤ E) :
    (∫ s in D..E, coneKernel D s) ≤ Real.sqrt D * (Real.pi / 2 - 1) := by
  have hT : 0 ≤ E / D - 1 := by rw [sub_nonneg, le_div_iff₀ hD]; simpa using hDE
  have he : D * (E / D - 1) + D = E := by field_simp; ring
  have h := intervalIntegral.smul_integral_comp_mul_add (fun s => coneKernel D s)
    (a := 0) (b := E / D - 1) D D
  simp only [smul_eq_mul, mul_zero, zero_add, he] at h
  have hi : (∫ s in D..E, coneKernel D s) =
      Real.sqrt D * ∫ t in (0 : ℝ)..(E / D - 1), tailKernel t := by
    rw [← h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact gtAxc_coneKernel_scale hD ht.1
  rw [hi]
  exact mul_le_mul_of_nonneg_left (gtAxc_tailKernel_integral_le hT) (Real.sqrt_nonneg _)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.273):
the cone envelope is continuous away from zero. -/
theorem gtAxc_coneKernel_continuous {D L E : ℝ} (hL : 0 < L) :
    ContinuousOn (coneKernel D) (Icc L E) := by
  unfold coneKernel
  apply ContinuousOn.div
  · exact continuousOn_const.sub
      ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
        (fun s hs => (hL.trans_le hs.1).ne'))).sqrt)
  · exact continuousOn_const.mul continuousOn_id.sqrt
  · intro s hs
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hL.trans_le hs.1)).ne'

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274):
below the splitting threshold the cone envelope integrates to a square-root
difference. -/
theorem gtAxc_coneKernel_head {D L E : ℝ} (hL : 0 < L) (hLE : L ≤ E) (hED : E ≤ D) :
    (∫ s in L..E, coneKernel D s) = Real.sqrt E - Real.sqrt L := by
  have heq : (∫ s in L..E, coneKernel D s) = ∫ s in L..E, 1 / (2 * Real.sqrt s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hLE] at hs
    have hs0 : 0 < s := hL.trans_le hs.1
    have h1 : 1 - D / s ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hs0]
      simpa using hs.2.trans hED
    simp [coneKernel, Real.sqrt_eq_zero_of_nonpos h1]
  rw [heq]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro s hs
    rw [uIcc_of_le hLE] at hs
    exact Real.hasDerivAt_sqrt (hL.trans_le hs.1).ne'
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id.sqrt)
      (fun s hs => by
        rw [uIcc_of_le hLE] at hs
        exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hL.trans_le hs.1)).ne')

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274-L.275):
the entire universal cone integral is bounded by `√D π/2 - √L`. -/
theorem gtAxc_coneKernel_integral_bound {D L E : ℝ}
    (hL : 0 < L) (hLD : L ≤ D) (hLE : L ≤ E) :
    (∫ s in L..E, coneKernel D s) ≤ Real.sqrt D * (Real.pi / 2) - Real.sqrt L := by
  have hD : 0 < D := hL.trans_le hLD
  by_cases hED : E ≤ D
  · rw [gtAxc_coneKernel_head hL hLE hED]
    have hs := Real.sqrt_le_sqrt hED
    have hp := mul_le_mul_of_nonneg_left Real.one_le_pi_div_two (Real.sqrt_nonneg D)
    nlinarith
  · have hDE : D ≤ E := le_of_not_ge hED
    have hi₁ := (gtAxc_coneKernel_continuous (D := D) (E := D) hL).intervalIntegrable_of_Icc (μ := volume) hLD
    have hi₂ := (gtAxc_coneKernel_continuous (D := D) (E := E) hD).intervalIntegrable_of_Icc (μ := volume) hDE
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      gtAxc_coneKernel_head hL hLD le_rfl]
    have ht := gtAxc_coneKernel_tail hD hDE
    nlinarith

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.273): the
universal cone envelope is nonnegative for a nonnegative threshold. -/
theorem gtAxc_coneKernel_nonneg {D s : ℝ} (hD : 0 ≤ D) (hs : 0 < s) :
    0 ≤ coneKernel D s := by
  have harg : 1 - D / s ≤ 1 := by linarith [div_nonneg hD hs.le]
  have hsqrt := Real.sqrt_le_sqrt harg
  apply div_nonneg
  · simpa using sub_nonneg.mpr hsqrt
  · positivity

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.274-L.275):
starting above the lower radius bound can only decrease the nonnegative
cone integral. -/
theorem gtAxc_coneKernel_integral_bound_from {D L R E : ℝ}
    (hL : 0 < L) (hLD : L ≤ D) (hLR : L ≤ R) (hRE : R ≤ E) :
    (∫ s in R..E, coneKernel D s) ≤ Real.sqrt D * (Real.pi / 2) - Real.sqrt L := by
  have hi := (gtAxc_coneKernel_continuous (D := D) (E := E) hL).intervalIntegrable_of_Icc
    (μ := volume) (hLR.trans hRE)
  have hh := intervalIntegral.integral_mono_interval hLR hRE le_rfl
    (show 0 ≤ᵐ[volume.restrict (Ioc L E)] coneKernel D from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact gtAxc_coneKernel_nonneg (hL.le.trans hLD) (hL.trans hs.1)) hi
  exact hh.trans (gtAxc_coneKernel_integral_bound hL hLD (hLR.trans hRE))

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.273-L.275):
change of variables through an increasing radius bounds every integrand
under the universal cone envelope. -/
theorem gtAxc_cone_integral_control {Y D L M : ℝ} {R R' f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 Y)))
    (hY : 0 ≤ Y) (hL : 0 < L) (hLD : L ≤ D) (hM : 0 ≤ M)
    (hc : ContinuousOn R (Icc 0 Y))
    (hd : ∀ t ∈ Ioo 0 Y, HasDerivAt R (R' t) t)
    (hd0 : ∀ t ∈ Ioo 0 Y, 0 ≤ R' t) (hLR : L ≤ R 0)
    (hb : ∀ t ∈ Icc 0 Y, |f t| ≤ M * (coneKernel D (R t) * R' t)) :
    IntervalIntegrable f volume 0 Y ∧
    |∫ t in (0 : ℝ)..Y, f t| ≤ M * (Real.sqrt D * (Real.pi / 2) - Real.sqrt L) := by
  have hmono : MonotoneOn R (Icc 0 Y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 Y) hc
    · simpa only [interior_Icc] using
        (fun t ht => (hd t ht).hasDerivWithinAt :
          ∀ t ∈ Ioo 0 Y, HasDerivWithinAt R (R' t) (Ioo 0 Y) t)
    · simpa only [interior_Icc] using hd0
  have hRE : R 0 ≤ R Y := hmono ⟨le_rfl, hY⟩ ⟨hY, le_rfl⟩ hY
  have hc' : ContinuousOn R (uIcc 0 Y) := by simpa only [uIcc_of_le hY] using hc
  have hd' : ∀ t ∈ Ioo (min 0 Y) (max 0 Y), HasDerivAt R (R' t) t := by
    simpa only [min_eq_left hY, max_eq_right hY] using hd
  have hd0' : ∀ t ∈ Ioo (min 0 Y) (max 0 Y), 0 ≤ R' t := by
    simpa only [min_eq_left hY, max_eq_right hY] using hd0
  have hg : IntervalIntegrable (coneKernel D) volume (R 0) (R Y) :=
    (gtAxc_coneKernel_continuous (D := D) (E := R Y) (hL.trans_le hLR)).intervalIntegrable_of_Icc hRE
  have hi : IntervalIntegrable (fun t => coneKernel D (R t) * R' t) volume 0 Y :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hc' hd' hd0').2 hg
  have hs : (∫ t in (0 : ℝ)..Y, coneKernel D (R t) * R' t) =
      ∫ s in R 0..R Y, coneKernel D s :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := coneKernel D) hc' hd' hd0'
  have hif : IntervalIntegrable f volume 0 Y := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hY]
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hY).1 (hi.const_mul M)).mono' hf
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le, ht.2.le⟩
  have hn := intervalIntegral.norm_integral_le_of_norm_le (f := f) hY
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hb t (Ioc_subset_Icc_self ht))) (hi.const_mul M)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, hs] at hn
  exact ⟨hif, hn.trans (mul_le_mul_of_nonneg_left
    (gtAxc_coneKernel_integral_bound_from hL hLD hLR hRE) hM)⟩


end CriticalCollapse.AxcK3
