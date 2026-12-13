module

public import CriticalCollapse.Proofs.H4Glue.RadiusMonomial

@[expose] public section
namespace CriticalCollapse.H4Glue

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784–1875):
product 1 of the seven-term differentiated Raychaudhuri identity is
bounded by the three printed radius monomials. -/
theorem h4R4II_product_0 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    (sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0)))*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))) ≤ 6*K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he0 : sourceMonomial U V W ((4*c + 5),(0),(0)) = sourceMonomial U V W ((3*c + 3),(0),(0))*sourceMonomial U V W ((c + 2),(0),(0)) := by
    have hh : (((4*c + 5),(0),(0)) : ℝ × ℝ × ℝ) = ((3*c + 3)+(c + 2),(0)+(0),(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb0 : sourceMonomial U V W ((3*c + 3),(0),(0))*sourceMonomial U V W ((c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he0]
    have hh := h4R4II_monomial_le (a := 4*c + 5) (b := 0) (c := 0) (A := 4*c + 5) (B := 0) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he1 : sourceMonomial U V W ((3*c + 3),(2*n - 1),(0)) = sourceMonomial U V W ((3*c + 3),(0),(0))*sourceMonomial U V W ((0),(2*n - 1),(0)) := by
    have hh : (((3*c + 3),(2*n - 1),(0)) : ℝ × ℝ × ℝ) = ((3*c + 3)+(0),(0)+(2*n - 1),(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb1 : sourceMonomial U V W ((3*c + 3),(0),(0))*sourceMonomial U V W ((0),(2*n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he1]
    have hh := h4R4II_monomial_le (a := 3*c + 3) (b := 2*n - 1) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he2 : sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) = sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((c + 2),(0),(0)) := by
    have hh : (((c + 2),(n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((0)+(c + 2),(n - 2)+(0),(-1/2)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb2 : sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he2]
    have hh := h4R4II_monomial_le (a := c + 2) (b := n - 2) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he3 : sourceMonomial U V W ((0),(3*n - 3),(-1/2)) = sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((0),(2*n - 1),(0)) := by
    have hh : (((0),(3*n - 3),(-1/2)) : ℝ × ℝ × ℝ) = ((0)+(0),(n - 2)+(2*n - 1),(-1/2)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb3 : sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((0),(2*n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he3]
    have hh := h4R4II_monomial_le (a := 0) (b := 3*n - 3) (c := -1/2) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 1/2) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he4 : sourceMonomial U V W ((c + 3/2),(n - 3),(0)) = sourceMonomial U V W ((-1/2),(n - 3),(0))*sourceMonomial U V W ((c + 2),(0),(0)) := by
    have hh : (((c + 3/2),(n - 3),(0)) : ℝ × ℝ × ℝ) = ((-1/2)+(c + 2),(n - 3)+(0),(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb4 : sourceMonomial U V W ((-1/2),(n - 3),(0))*sourceMonomial U V W ((c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he4]
    have hh := h4R4II_monomial_le (a := c + 3/2) (b := n - 3) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he5 : sourceMonomial U V W ((-1/2),(3*n - 4),(0)) = sourceMonomial U V W ((-1/2),(n - 3),(0))*sourceMonomial U V W ((0),(2*n - 1),(0)) := by
    have hh : (((-1/2),(3*n - 4),(0)) : ℝ × ℝ × ℝ) = ((-1/2)+(0),(n - 3)+(2*n - 1),(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb5 : sourceMonomial U V W ((-1/2),(n - 3),(0))*sourceMonomial U V W ((0),(2*n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he5]
    have hh := h4R4II_monomial_le (a := -1/2) (b := 3*n - 4) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 1/2) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he : (sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0)))*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))) = (sourceMonomial U V W ((3*c + 3),(0),(0))*sourceMonomial U V W ((c + 2),(0),(0)))+(sourceMonomial U V W ((3*c + 3),(0),(0))*sourceMonomial U V W ((0),(2*n - 1),(0)))+(sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((c + 2),(0),(0)))+(sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((0),(2*n - 1),(0)))+(sourceMonomial U V W ((-1/2),(n - 3),(0))*sourceMonomial U V W ((c + 2),(0),(0)))+(sourceMonomial U V W ((-1/2),(n - 3),(0))*sourceMonomial U V W ((0),(2*n - 1),(0))) := by ring
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5]

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784–1875):
product 2 of the seven-term differentiated Raychaudhuri identity is
bounded by the three printed radius monomials. -/
theorem h4R4II_product_1 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    (sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2)))*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))) ≤ 6*K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he0 : sourceMonomial U V W ((4*c + 5),(0),(0)) = sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((2*c + 3),(0),(0)) := by
    have hh : (((4*c + 5),(0),(0)) : ℝ × ℝ × ℝ) = ((2*c + 2)+(2*c + 3),(0)+(0),(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb0 : sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((2*c + 3),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he0]
    have hh := h4R4II_monomial_le (a := 4*c + 5) (b := 0) (c := 0) (A := 4*c + 5) (B := 0) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he1 : sourceMonomial U V W ((3*c + 4),(n - 1),(-1/2)) = sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((c + 2),(n - 1),(-1/2)) := by
    have hh : (((3*c + 4),(n - 1),(-1/2)) : ℝ × ℝ × ℝ) = ((2*c + 2)+(c + 2),(0)+(n - 1),(0)+(-1/2)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb1 : sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((c + 2),(n - 1),(-1/2)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he1]
    have hh := h4R4II_monomial_le (a := 3*c + 4) (b := n - 1) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he2 : sourceMonomial U V W ((2*c + 2),(2*n - 2),(0)) = sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((0),(2*n - 2),(0)) := by
    have hh : (((2*c + 2),(2*n - 2),(0)) : ℝ × ℝ × ℝ) = ((2*c + 2)+(0),(0)+(2*n - 2),(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb2 : sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((0),(2*n - 2),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he2]
    have hh := h4R4II_monomial_le (a := 2*c + 2) (b := 2*n - 2) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he3 : sourceMonomial U V W ((2*c + 3),(n - 2),(-1/2)) = sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((2*c + 3),(0),(0)) := by
    have hh : (((2*c + 3),(n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((0)+(2*c + 3),(n - 2)+(0),(-1/2)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb3 : sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((2*c + 3),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he3]
    have hh := h4R4II_monomial_le (a := 2*c + 3) (b := n - 2) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he4 : sourceMonomial U V W ((c + 2),(2*n - 3),(-1)) = sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((c + 2),(n - 1),(-1/2)) := by
    have hh : (((c + 2),(2*n - 3),(-1)) : ℝ × ℝ × ℝ) = ((0)+(c + 2),(n - 2)+(n - 1),(-1/2)+(-1/2)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb4 : sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((c + 2),(n - 1),(-1/2)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he4]
    have hh := h4R4II_monomial_le (a := c + 2) (b := 2*n - 3) (c := -1) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 1/2) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he5 : sourceMonomial U V W ((0),(3*n - 4),(-1/2)) = sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((0),(2*n - 2),(0)) := by
    have hh : (((0),(3*n - 4),(-1/2)) : ℝ × ℝ × ℝ) = ((0)+(0),(n - 2)+(2*n - 2),(-1/2)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb5 : sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((0),(2*n - 2),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he5]
    have hh := h4R4II_monomial_le (a := 0) (b := 3*n - 4) (c := -1/2) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 1/2) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he : (sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2)))*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))) = (sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((2*c + 3),(0),(0)))+(sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((c + 2),(n - 1),(-1/2)))+(sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((0),(2*n - 2),(0)))+(sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((2*c + 3),(0),(0)))+(sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((c + 2),(n - 1),(-1/2)))+(sourceMonomial U V W ((0),(n - 2),(-1/2))*sourceMonomial U V W ((0),(2*n - 2),(0))) := by ring
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5]

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784–1875):
product 3 of the seven-term differentiated Raychaudhuri identity is
bounded by the three printed radius monomials. -/
theorem h4R4II_product_2 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    (sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2)))*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0))) ≤ 6*K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he0 : sourceMonomial U V W ((4*c + 5),(0),(0)) = sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((3*c + 4),(0),(0)) := by
    have hh : (((4*c + 5),(0),(0)) : ℝ × ℝ × ℝ) = ((c + 1)+(3*c + 4),(0)+(0),(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb0 : sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((3*c + 4),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he0]
    have hh := h4R4II_monomial_le (a := 4*c + 5) (b := 0) (c := 0) (A := 4*c + 5) (B := 0) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he1 : sourceMonomial U V W ((2*c + 3),(n - 2),(-1/2)) = sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by
    have hh : (((2*c + 3),(n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((c + 1)+(c + 2),(0)+(n - 2),(0)+(-1/2)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb1 : sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he1]
    have hh := h4R4II_monomial_le (a := 2*c + 3) (b := n - 2) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he2 : sourceMonomial U V W ((c + 1),(2*n - 3),(0)) = sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((0),(2*n - 3),(0)) := by
    have hh : (((c + 1),(2*n - 3),(0)) : ℝ × ℝ × ℝ) = ((c + 1)+(0),(0)+(2*n - 3),(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb2 : sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((0),(2*n - 3),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he2]
    have hh := h4R4II_monomial_le (a := c + 1) (b := 2*n - 3) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he3 : sourceMonomial U V W ((3*c + 4),(n - 1),(-1/2)) = sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((3*c + 4),(0),(0)) := by
    have hh : (((3*c + 4),(n - 1),(-1/2)) : ℝ × ℝ × ℝ) = ((0)+(3*c + 4),(n - 1)+(0),(-1/2)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb3 : sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((3*c + 4),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he3]
    have hh := h4R4II_monomial_le (a := 3*c + 4) (b := n - 1) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he4 : sourceMonomial U V W ((c + 2),(2*n - 3),(-1)) = sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by
    have hh : (((c + 2),(2*n - 3),(-1)) : ℝ × ℝ × ℝ) = ((0)+(c + 2),(n - 1)+(n - 2),(-1/2)+(-1/2)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb4 : sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he4]
    have hh := h4R4II_monomial_le (a := c + 2) (b := 2*n - 3) (c := -1) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 1/2) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he5 : sourceMonomial U V W ((0),(3*n - 4),(-1/2)) = sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((0),(2*n - 3),(0)) := by
    have hh : (((0),(3*n - 4),(-1/2)) : ℝ × ℝ × ℝ) = ((0)+(0),(n - 1)+(2*n - 3),(-1/2)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  have hb5 : sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((0),(2*n - 3),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
    rw [← he5]
    have hh := h4R4II_monomial_le (a := 0) (b := 3*n - 4) (c := -1/2) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 1/2) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))
  have he : (sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2)))*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0))) = (sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((3*c + 4),(0),(0)))+(sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 2),(n - 2),(-1/2)))+(sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((0),(2*n - 3),(0)))+(sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((3*c + 4),(0),(0)))+(sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((c + 2),(n - 2),(-1/2)))+(sourceMonomial U V W ((0),(n - 1),(-1/2))*sourceMonomial U V W ((0),(2*n - 3),(0))) := by ring
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5]

end CriticalCollapse.H4Glue
