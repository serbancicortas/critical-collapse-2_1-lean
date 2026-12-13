module

public import CriticalCollapse.Proofs.AxcK.LemmaK

@[expose] public section

namespace CriticalCollapse.AxcLip

open Real

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.310):
the exact positive-radius inverse-square-root difference formula. -/
theorem inverse_sqrt_difference {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| =
      |r - s| / (Real.sqrt r * Real.sqrt s * (Real.sqrt r + Real.sqrt s)) := by
  have hR := Real.sqrt_pos.mpr hr
  have hS := Real.sqrt_pos.mpr hs
  have hsqR := Real.sq_sqrt hr.le
  have hsqS := Real.sq_sqrt hs.le
  have hsum : Real.sqrt r + Real.sqrt s ≠ 0 := by positivity
  have he : (Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹ =
      (s - r) / (Real.sqrt r * Real.sqrt s * (Real.sqrt r + Real.sqrt s)) := by
    field_simp
    nlinarith
  rw [he, abs_div, abs_of_pos (by positivity :
    0 < Real.sqrt r * Real.sqrt s * (Real.sqrt r + Real.sqrt s)), abs_sub_comm]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.310):
the inverse-square-root difference is controlled by any positive common
lower bound t for the two radii. -/
theorem inverse_sqrt_difference_le {r s t : ℝ} (ht : 0 < t)
    (htr : t ≤ r) (hts : t ≤ s) :
    |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| ≤ |r - s| / (2 * t * Real.sqrt t) := by
  have hr := ht.trans_le htr
  have hs := ht.trans_le hts
  rw [inverse_sqrt_difference hr hs]
  have hR := Real.sqrt_le_sqrt htr
  have hS := Real.sqrt_le_sqrt hts
  have hprod : t ≤ Real.sqrt r * Real.sqrt s := by
    calc
      t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
      _ ≤ Real.sqrt r * Real.sqrt s :=
        mul_le_mul hR hS (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum : 2 * Real.sqrt t ≤ Real.sqrt r + Real.sqrt s := by linarith
  have hd : 2 * t * Real.sqrt t ≤
      Real.sqrt r * Real.sqrt s * (Real.sqrt r + Real.sqrt s) := by
    nlinarith [mul_le_mul hprod hsum (by positivity : 0 ≤ 2 * Real.sqrt t)
      (by positivity : 0 ≤ Real.sqrt r * Real.sqrt s)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hd

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 estimate E, L.312):
an edge radius bounded by both interior radii cancels the singular factor. -/
theorem edge_weight_difference_le {r s t e : ℝ} (ht : 0 < t)
    (htr : t ≤ r) (hts : t ≤ s) (he : e ≤ t) :
    Real.sqrt e * |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| ≤ |r - s| / (2 * t) := by
  have h1 := mul_le_mul_of_nonneg_left (inverse_sqrt_difference_le ht htr hts)
    (Real.sqrt_nonneg e)
  have h2 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he)
    (div_nonneg (abs_nonneg (r - s)) (by positivity : 0 ≤ 2 * t * Real.sqrt t))
  have hroot := Real.sqrt_pos.mpr ht
  calc
    Real.sqrt e * |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| ≤
        Real.sqrt t * (|r - s| / (2 * t * Real.sqrt t)) := h1.trans h2
    _ = |r - s| / (2 * t) := by field_simp

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 estimate T1, L.313,
review C-2): comparable radii allow a square-root ratio at most sqrt(2). -/
theorem inverse_sqrt_difference_mul_sqrt_le {r s t : ℝ} (ht : 0 < t)
    (htr : t ≤ r) (hts : t ≤ s) (hrt : r ≤ 2 * t) :
    Real.sqrt r * |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| ≤
      Real.sqrt 2 * |r - s| / (2 * t) := by
  have hrt' : Real.sqrt r ≤ Real.sqrt 2 * Real.sqrt t := by
    calc
      Real.sqrt r ≤ Real.sqrt (2 * t) := Real.sqrt_le_sqrt hrt
      _ = Real.sqrt 2 * Real.sqrt t := Real.sqrt_mul (by norm_num) t
  have h1 := mul_le_mul_of_nonneg_left (inverse_sqrt_difference_le ht htr hts)
    (Real.sqrt_nonneg r)
  have h2 := mul_le_mul_of_nonneg_right hrt'
    (div_nonneg (abs_nonneg (r - s)) (by positivity : 0 ≤ 2 * t * Real.sqrt t))
  have hroot := Real.sqrt_pos.mpr ht
  calc
    Real.sqrt r * |(Real.sqrt r)⁻¹ - (Real.sqrt s)⁻¹| ≤
        (Real.sqrt 2 * Real.sqrt t) * (|r - s| / (2 * t * Real.sqrt t)) := h1.trans h2
    _ = Real.sqrt 2 * |r - s| / (2 * t) := by field_simp

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.309-L.310):
the geometric double-integral ratio xy/(bx+ay) is bounded by x/a and y/b. -/
theorem rectangle_ratio_le {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hl : 0 < b * x + a * y) :
    x * y / (b * x + a * y) ≤ min (x / a) (y / b) := by
  apply le_min
  · apply (div_le_div_iff₀ hl ha).2
    nlinarith [mul_nonneg hb.le (sq_nonneg x)]
  · apply (div_le_div_iff₀ hl hb).2
    nlinarith [mul_nonneg ha.le (sq_nonneg y)]

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.313-L.315):
the constants of T1, T2a and T2b sum to at most 6 gamma times the input bound. -/
theorem transport_constants_sum {γ S : ℝ} (hγ : 1 ≤ γ) (hS : 0 ≤ S) :
    2 * Real.sqrt 2 * γ * S + 2 * S + S ≤ 6 * γ * S := by
  have hroot : Real.sqrt 2 ≤ (3 : ℝ) / 2 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have h1 := mul_le_mul_of_nonneg_right hroot (by positivity : 0 ≤ 2 * γ * S)
  have h2 := mul_le_mul_of_nonneg_right hγ hS
  nlinarith

end CriticalCollapse.AxcLip
