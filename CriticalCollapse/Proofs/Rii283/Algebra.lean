module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Rii283

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): the square-root factor in the outgoing trace comparison. -/
lemma sqrt_ratio_sub_one {r a t : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (h : |r - a| ≤ t * a) :
    |Real.sqrt r / Real.sqrt a - 1| ≤ t := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hr2 := Real.sq_sqrt hr
  have ha2 := Real.sq_sqrt ha.le
  have hfac : |Real.sqrt r - Real.sqrt a| * (Real.sqrt r + Real.sqrt a) = |r - a| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt r + Real.sqrt a), ← abs_mul]
    congr 1
    nlinarith
  have hmul : |Real.sqrt r - Real.sqrt a| * Real.sqrt a ≤ t * a := by
    calc
      _ ≤ |Real.sqrt r - Real.sqrt a| * (Real.sqrt r + Real.sqrt a)  := by nlinarith [mul_nonneg (abs_nonneg (Real.sqrt r - Real.sqrt a)) (Real.sqrt_nonneg r)]
      _ = |r - a| := hfac
      _ ≤ t * a := h
  rw [div_sub_one hs.ne', abs_div, abs_of_pos hs, div_le_iff₀ hs]
  have hm : |Real.sqrt r - Real.sqrt a| * Real.sqrt a ≤ (t * Real.sqrt a) * Real.sqrt a := by
    calc
      _ ≤ t * a := hmul
      _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt ha.le]
  exact le_of_mul_le_mul_right hm hs


/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): two small multiplicative errors remain small after multiplication. -/
lemma product_relative_error {x y a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : |x - 1| ≤ a * t) (hy : |y - 1| ≤ b * t) :
    |x * y - 1| ≤ (a + b + a * b) * t := by
  have hm : |(x - 1) * (y - 1)| ≤ (a * t) * (b * t) := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (mul_nonneg ha ht)
  have hsq : t * t ≤ t := by nlinarith
  calc
    |x * y - 1| = |(x - 1) * (y - 1) + (x - 1) + (y - 1)| := by congr 1; ring
    _ ≤ |(x - 1) * (y - 1)| + |x - 1| + |y - 1| :=
      by
        have h1 := abs_add_le ((x - 1) * (y - 1) + (x - 1)) (y - 1)
        have h2 := abs_add_le ((x - 1) * (y - 1)) (x - 1)
        linarith
    _ ≤ (a * t) * (b * t) + a * t + b * t := by gcongr
    _ ≤ (a + b + a * b) * t := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg ha hb)]

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1606): a relative bootstrap perturbation preserves two-sided comparison. -/
lemma comparison_of_perturbation {x a w l h t : ℝ} (_hw : 0 ≤ w)
    (hlo : l * w ≤ a) (hhi : a ≤ h * w) (he : |x - a| ≤ t * w) :
    (l - t) * w ≤ x ∧ x ≤ (h + t) * w := by
  obtain ⟨he1, he2⟩ := abs_le.mp he
  constructor <;> nlinarith

end CriticalCollapse.Rii283
