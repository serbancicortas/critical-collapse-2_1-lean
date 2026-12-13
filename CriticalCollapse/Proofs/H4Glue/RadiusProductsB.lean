module

public import CriticalCollapse.Proofs.H4Glue.RadiusMonomial

@[expose] public section
namespace CriticalCollapse.H4Glue

private theorem radiusProduct_3_row_0 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he0 : sourceMonomial U V W ((2*c + 2),(2*n - 2),(0)) = sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) := by
    have hh : (((2*c + 2),(2*n - 2),(0)) : ℝ × ℝ × ℝ) = ((2*c + 3)+(-1/2)+(-1/2),(0)+(n - 1)+(n - 1),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he0]
  have hh := h4R4II_monomial_le (a := 2*c + 2) (b := 2*n - 2) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_1 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he1 : sourceMonomial U V W ((3*c + 7/2),(n - 1),(0)) = sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)) := by
    have hh : (((3*c + 7/2),(n - 1),(0)) : ℝ × ℝ × ℝ) = ((2*c + 3)+(-1/2)+(c + 1),(0)+(n - 1)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he1]
  have hh := h4R4II_monomial_le (a := 3*c + 7/2) (b := n - 1) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_2 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he2 : sourceMonomial U V W ((3*c + 7/2),(n - 1),(0)) = sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) := by
    have hh : (((3*c + 7/2),(n - 1),(0)) : ℝ × ℝ × ℝ) = ((2*c + 3)+(c + 1)+(-1/2),(0)+(0)+(n - 1),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he2]
  have hh := h4R4II_monomial_le (a := 3*c + 7/2) (b := n - 1) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_3 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he3 : sourceMonomial U V W ((4*c + 5),(0),(0)) = sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0)) := by
    have hh : (((4*c + 5),(0),(0)) : ℝ × ℝ × ℝ) = ((2*c + 3)+(c + 1)+(c + 1),(0)+(0)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he3]
  have hh := h4R4II_monomial_le (a := 4*c + 5) (b := 0) (c := 0) (A := 4*c + 5) (B := 0) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_4 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he4 : sourceMonomial U V W ((c + 1),(3*n - 3),(-1/2)) = sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) := by
    have hh : (((c + 1),(3*n - 3),(-1/2)) : ℝ × ℝ × ℝ) = ((c + 2)+(-1/2)+(-1/2),(n - 1)+(n - 1)+(n - 1),(-1/2)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he4]
  have hh := h4R4II_monomial_le (a := c + 1) (b := 3*n - 3) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 1) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_5 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he5 : sourceMonomial U V W ((2*c + 5/2),(2*n - 2),(-1/2)) = sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)) := by
    have hh : (((2*c + 5/2),(2*n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((c + 2)+(-1/2)+(c + 1),(n - 1)+(n - 1)+(0),(-1/2)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he5]
  have hh := h4R4II_monomial_le (a := 2*c + 5/2) (b := 2*n - 2) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_6 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he6 : sourceMonomial U V W ((2*c + 5/2),(2*n - 2),(-1/2)) = sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) := by
    have hh : (((2*c + 5/2),(2*n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((c + 2)+(c + 1)+(-1/2),(n - 1)+(0)+(n - 1),(-1/2)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he6]
  have hh := h4R4II_monomial_le (a := 2*c + 5/2) (b := 2*n - 2) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_7 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he7 : sourceMonomial U V W ((3*c + 4),(n - 1),(-1/2)) = sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0)) := by
    have hh : (((3*c + 4),(n - 1),(-1/2)) : ℝ × ℝ × ℝ) = ((c + 2)+(c + 1)+(c + 1),(n - 1)+(0)+(0),(-1/2)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he7]
  have hh := h4R4II_monomial_le (a := 3*c + 4) (b := n - 1) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_8 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he8 : sourceMonomial U V W ((-1),(4*n - 4),(0)) = sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) := by
    have hh : (((-1),(4*n - 4),(0)) : ℝ × ℝ × ℝ) = ((0)+(-1/2)+(-1/2),(2*n - 2)+(n - 1)+(n - 1),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he8]
  have hh := h4R4II_monomial_le (a := -1) (b := 4*n - 4) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 1) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_9 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he9 : sourceMonomial U V W ((c + 1/2),(3*n - 3),(0)) = sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)) := by
    have hh : (((c + 1/2),(3*n - 3),(0)) : ℝ × ℝ × ℝ) = ((0)+(-1/2)+(c + 1),(2*n - 2)+(n - 1)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he9]
  have hh := h4R4II_monomial_le (a := c + 1/2) (b := 3*n - 3) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 3/2) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_10 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he10 : sourceMonomial U V W ((c + 1/2),(3*n - 3),(0)) = sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)) := by
    have hh : (((c + 1/2),(3*n - 3),(0)) : ℝ × ℝ × ℝ) = ((0)+(c + 1)+(-1/2),(2*n - 2)+(0)+(n - 1),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he10]
  have hh := h4R4II_monomial_le (a := c + 1/2) (b := 3*n - 3) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 3/2) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_3_row_11 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he11 : sourceMonomial U V W ((2*c + 2),(2*n - 2),(0)) = sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0)) := by
    have hh : (((2*c + 2),(2*n - 2),(0)) : ℝ × ℝ × ℝ) = ((0)+(c + 1)+(c + 1),(2*n - 2)+(0)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he11]
  have hh := h4R4II_monomial_le (a := 2*c + 2) (b := 2*n - 2) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784–1875):
product 4 of the seven-term differentiated Raychaudhuri identity is
bounded by the three printed radius monomials. -/
theorem h4R4II_product_3 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    (sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))) ≤ 12*K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hb0 := radiusProduct_3_row_0 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb1 := radiusProduct_3_row_1 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb2 := radiusProduct_3_row_2 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb3 := radiusProduct_3_row_3 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb4 := radiusProduct_3_row_4 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb5 := radiusProduct_3_row_5 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb6 := radiusProduct_3_row_6 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb7 := radiusProduct_3_row_7 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb8 := radiusProduct_3_row_8 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb9 := radiusProduct_3_row_9 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb10 := radiusProduct_3_row_10 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb11 := radiusProduct_3_row_11 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have he : (sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))) = (sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)))+(sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)))+(sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)))+(sourceMonomial U V W ((2*c + 3),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0)))+(sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)))+(sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)))+(sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)))+(sourceMonomial U V W ((c + 2),(n - 1),(-1/2))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0)))+(sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)))+(sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0)))+(sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0)))+(sourceMonomial U V W ((0),(2*n - 2),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))) := by ring
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11]

private theorem radiusProduct_4_row_0 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he0 : sourceMonomial U V W ((c + 1),(2*n - 3),(0)) = sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) := by
    have hh : (((c + 1),(2*n - 3),(0)) : ℝ × ℝ × ℝ) = ((c + 2)+(-1/2)+(-1/2),(0)+(n - 1)+(n - 2),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he0]
  have hh := h4R4II_monomial_le (a := c + 1) (b := 2*n - 3) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_4_row_1 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he1 : sourceMonomial U V W ((3*c + 7/2),(n - 1),(0)) = sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) := by
    have hh : (((3*c + 7/2),(n - 1),(0)) : ℝ × ℝ × ℝ) = ((c + 2)+(-1/2)+(2*c + 2),(0)+(n - 1)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he1]
  have hh := h4R4II_monomial_le (a := 3*c + 7/2) (b := n - 1) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_4_row_2 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he2 : sourceMonomial U V W ((2*c + 5/2),(n - 2),(0)) = sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) := by
    have hh : (((2*c + 5/2),(n - 2),(0)) : ℝ × ℝ × ℝ) = ((c + 2)+(c + 1)+(-1/2),(0)+(0)+(n - 2),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he2]
  have hh := h4R4II_monomial_le (a := 2*c + 5/2) (b := n - 2) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_4_row_3 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he3 : sourceMonomial U V W ((4*c + 5),(0),(0)) = sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) := by
    have hh : (((4*c + 5),(0),(0)) : ℝ × ℝ × ℝ) = ((c + 2)+(c + 1)+(2*c + 2),(0)+(0)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he3]
  have hh := h4R4II_monomial_le (a := 4*c + 5) (b := 0) (c := 0) (A := 4*c + 5) (B := 0) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_4_row_4 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he4 : sourceMonomial U V W ((-1),(4*n - 4),(0)) = sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) := by
    have hh : (((-1),(4*n - 4),(0)) : ℝ × ℝ × ℝ) = ((0)+(-1/2)+(-1/2),(2*n - 1)+(n - 1)+(n - 2),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he4]
  have hh := h4R4II_monomial_le (a := -1) (b := 4*n - 4) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 1) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_4_row_5 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he5 : sourceMonomial U V W ((2*c + 3/2),(3*n - 2),(0)) = sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) := by
    have hh : (((2*c + 3/2),(3*n - 2),(0)) : ℝ × ℝ × ℝ) = ((0)+(-1/2)+(2*c + 2),(2*n - 1)+(n - 1)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he5]
  have hh := h4R4II_monomial_le (a := 2*c + 3/2) (b := 3*n - 2) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 1/2) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_4_row_6 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he6 : sourceMonomial U V W ((c + 1/2),(3*n - 3),(0)) = sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) := by
    have hh : (((c + 1/2),(3*n - 3),(0)) : ℝ × ℝ × ℝ) = ((0)+(c + 1)+(-1/2),(2*n - 1)+(0)+(n - 2),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he6]
  have hh := h4R4II_monomial_le (a := c + 1/2) (b := 3*n - 3) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 3/2) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_4_row_7 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he7 : sourceMonomial U V W ((3*c + 3),(2*n - 1),(0)) = sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) := by
    have hh : (((3*c + 3),(2*n - 1),(0)) : ℝ × ℝ × ℝ) = ((0)+(c + 1)+(2*c + 2),(2*n - 1)+(0)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he7]
  have hh := h4R4II_monomial_le (a := 3*c + 3) (b := 2*n - 1) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784–1875):
product 5 of the seven-term differentiated Raychaudhuri identity is
bounded by the three printed radius monomials. -/
theorem h4R4II_product_4 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    (sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))) ≤ 8*K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hb0 := radiusProduct_4_row_0 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb1 := radiusProduct_4_row_1 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb2 := radiusProduct_4_row_2 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb3 := radiusProduct_4_row_3 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb4 := radiusProduct_4_row_4 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb5 := radiusProduct_4_row_5 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb6 := radiusProduct_4_row_6 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb7 := radiusProduct_4_row_7 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have he : (sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))) = (sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)))+(sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)))+(sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)))+(sourceMonomial U V W ((c + 2),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)))+(sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)))+(sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)))+(sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)))+(sourceMonomial U V W ((0),(2*n - 1),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0))) := by ring
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7]

private theorem radiusProduct_5_row_0 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he0 : sourceMonomial U V W ((0),(2*n - 4),(0)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) := by
    have hh : (((0),(2*n - 4),(0)) : ℝ × ℝ × ℝ) = ((1)+(-1/2)+(-1/2),(0)+(n - 2)+(n - 2),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he0]
  have hh := h4R4II_monomial_le (a := 0) (b := 2*n - 4) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_5_row_1 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he1 : sourceMonomial U V W ((2*c + 5/2),(n - 2),(0)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) := by
    have hh : (((2*c + 5/2),(n - 2),(0)) : ℝ × ℝ × ℝ) = ((1)+(-1/2)+(2*c + 2),(0)+(n - 2)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he1]
  have hh := h4R4II_monomial_le (a := 2*c + 5/2) (b := n - 2) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_5_row_2 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he2 : sourceMonomial U V W ((2*c + 5/2),(n - 2),(0)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)) := by
    have hh : (((2*c + 5/2),(n - 2),(0)) : ℝ × ℝ × ℝ) = ((1)+(2*c + 2)+(-1/2),(0)+(0)+(n - 2),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he2]
  have hh := h4R4II_monomial_le (a := 2*c + 5/2) (b := n - 2) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_5_row_3 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he3 : sourceMonomial U V W ((4*c + 5),(0),(0)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)) := by
    have hh : (((4*c + 5),(0),(0)) : ℝ × ℝ × ℝ) = ((1)+(2*c + 2)+(2*c + 2),(0)+(0)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he3]
  have hh := h4R4II_monomial_le (a := 4*c + 5) (b := 0) (c := 0) (A := 4*c + 5) (B := 0) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784–1875):
product 6 of the seven-term differentiated Raychaudhuri identity is
bounded by the three printed radius monomials. -/
theorem h4R4II_product_5 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    (sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))) ≤ 4*K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hb0 := radiusProduct_5_row_0 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb1 := radiusProduct_5_row_1 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb2 := radiusProduct_5_row_2 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb3 := radiusProduct_5_row_3 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have he : (sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))) = (sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)))+(sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0))*sourceMonomial U V W ((2*c + 2),(0),(0)))+(sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((-1/2),(n - 2),(0)))+(sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0))*sourceMonomial U V W ((2*c + 2),(0),(0))) := by ring
  rw [he]
  linarith only [hb0,hb1,hb2,hb3]

private theorem radiusProduct_6_row_0 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((3*c + 3),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he0 : sourceMonomial U V W ((3*c + 7/2),(n - 1),(0)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((3*c + 3),(0),(0)) := by
    have hh : (((3*c + 7/2),(n - 1),(0)) : ℝ × ℝ × ℝ) = ((1)+(-1/2)+(3*c + 3),(0)+(n - 1)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he0]
  have hh := h4R4II_monomial_le (a := 3*c + 7/2) (b := n - 1) (c := 0) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_6_row_1 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 3),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he1 : sourceMonomial U V W ((0),(2*n - 4),(0)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 3),(0)) := by
    have hh : (((0),(2*n - 4),(0)) : ℝ × ℝ × ℝ) = ((1)+(-1/2)+(-1/2),(0)+(n - 1)+(n - 3),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he1]
  have hh := h4R4II_monomial_le (a := 0) (b := 2*n - 4) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_6_row_2 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(n - 2),(-1/2)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he2 : sourceMonomial U V W ((c + 3/2),(2*n - 3),(-1/2)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(n - 2),(-1/2)) := by
    have hh : (((c + 3/2),(2*n - 3),(-1/2)) : ℝ × ℝ × ℝ) = ((1)+(-1/2)+(c + 1),(0)+(n - 1)+(n - 2),(0)+(0)+(-1/2)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he2]
  have hh := h4R4II_monomial_le (a := c + 3/2) (b := 2*n - 3) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 1/2) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_6_row_3 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((3*c + 3),(0),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he3 : sourceMonomial U V W ((4*c + 5),(0),(0)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((3*c + 3),(0),(0)) := by
    have hh : (((4*c + 5),(0),(0)) : ℝ × ℝ × ℝ) = ((1)+(c + 1)+(3*c + 3),(0)+(0)+(0),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he3]
  have hh := h4R4II_monomial_le (a := 4*c + 5) (b := 0) (c := 0) (A := 4*c + 5) (B := 0) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_6_row_4 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 3),(0)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he4 : sourceMonomial U V W ((c + 3/2),(n - 3),(0)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 3),(0)) := by
    have hh : (((c + 3/2),(n - 3),(0)) : ℝ × ℝ × ℝ) = ((1)+(c + 1)+(-1/2),(0)+(0)+(n - 3),(0)+(0)+(0)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he4]
  have hh := h4R4II_monomial_le (a := c + 3/2) (b := n - 3) (c := 0) (A := 0) (B := n - 3) (D := 0) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

private theorem radiusProduct_6_row_5 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(n - 2),(-1/2)) ≤ K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hT0 : 0 ≤ sourceMonomial U V W ((4*c + 5),(0),(0)) := by unfold sourceMonomial; positivity
  have hT1 : 0 ≤ sourceMonomial U V W ((c + 2),(n - 2),(-1/2)) := by unfold sourceMonomial; positivity
  have hT2 : 0 ≤ sourceMonomial U V W ((0),(n - 3),(0)) := by unfold sourceMonomial; positivity
  have he5 : sourceMonomial U V W ((2*c + 3),(n - 2),(-1/2)) = sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(n - 2),(-1/2)) := by
    have hh : (((2*c + 3),(n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((1)+(c + 1)+(c + 1),(0)+(0)+(n - 2),(0)+(0)+(-1/2)) := by ext <;> ring
    rw [hh]
    simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
    ring
  rw [← he5]
  have hh := h4R4II_monomial_le (a := 2*c + 3) (b := n - 2) (c := -1/2) (A := c + 2) (B := n - 2) (D := -1/2) (l := 0) (t := 0) hU hV hW hU1 hV1 hWU hK hcurve (by norm_num) (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [hT0,hT1,hT2]) (by positivity))

/-- Graph node H4-R4II (H4-CHECK L104–106; arXiv v1 L.1784–1875):
product 7 of the seven-term differentiated Raychaudhuri identity is
bounded by the three printed radius monomials. -/
theorem h4R4II_product_6 {U V W K n c : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c) :
    (sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2))) ≤ 6*K^4*(sourceMonomial U V W ((4*c + 5),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(n - 3),(0))) := by
  have hb0 := radiusProduct_6_row_0 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb1 := radiusProduct_6_row_1 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb2 := radiusProduct_6_row_2 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb3 := radiusProduct_6_row_3 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb4 := radiusProduct_6_row_4 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have hb5 := radiusProduct_6_row_5 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  have he : (sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2))) = (sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((3*c + 3),(0),(0)))+(sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((-1/2),(n - 3),(0)))+(sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 1),(0))*sourceMonomial U V W ((c + 1),(n - 2),(-1/2)))+(sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((3*c + 3),(0),(0)))+(sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((-1/2),(n - 3),(0)))+(sourceMonomial U V W ((1),(0),(0))*sourceMonomial U V W ((c + 1),(0),(0))*sourceMonomial U V W ((c + 1),(n - 2),(-1/2))) := by ring
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5]

end CriticalCollapse.H4Glue
