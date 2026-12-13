module

public import CriticalCollapse.Proofs.H4Glue.Monomial

@[expose] public section
namespace CriticalCollapse.H4Glue
open Upg277

private theorem sourceProduct_4_row_0 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (3*c2+4,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((5 - 3/(2*n)),(n - 1),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(3*c2+4)+(-1/2),(n-1)+(0)+(0),(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_4_row_1 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W (((n - 1/2)/n),(2*n - 3),(-1/2)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (c2+2,n-2,-1/2)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : ((((n - 1/2)/n),(2*n - 3),(-1/2)) : ℝ × ℝ × ℝ) = ((-3/2)+(c2+2)+(-1/2),(n-1)+(n-2)+(0),(0)+(-1/2)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_4_row_2 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((-2),(3*n - 4),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (0,2*n-3,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((-2),(3*n - 4),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(0)+(-1/2),(n-1)+(2*n-3)+(0),(0)+(0)+(0)) := by
    ext <;> ring
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_4_row_3 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((15/2 - 2/n),(0),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (3*c2+4,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((15/2 - 2/n),(0),(0)) : ℝ × ℝ × ℝ) = ((c2)+(3*c2+4)+(-1/2),(0)+(0)+(0),(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_4_row_4 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((7/2 - 1/n),(n - 2),(-1/2)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (c2+2,n-2,-1/2)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((7/2 - 1/n),(n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((c2)+(c2+2)+(-1/2),(0)+(n-2)+(0),(0)+(-1/2)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_4_row_5 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W (((n - 1)/(2*n)),(2*n - 3),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (0,2*n-3,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : ((((n - 1)/(2*n)),(2*n - 3),(0)) : ℝ × ℝ × ℝ) = ((c2)+(0)+(-1/2),(0)+(2*n-3)+(0),(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

/-- Graph node H4-RII#exponent-bookkeeping, product 5/13
(H4MG-CLOSE L31–45,52 and section 1.4): insert the printed factor
monomials into this source product. Every expanded monomial is in
the existing source list; multiplicities are retained in the bound. -/
theorem h4Rii_product_4 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))*(sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0))*(sourceMonomial U V W (-1/2,0,0)) ≤
      6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have he0 := sourceProduct_4_row_0 hn hU hV hW
  have hb0 : sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he1 := sourceProduct_4_row_1 hn hU hV hW
  have hb1 : sourceMonomial U V W (((n - 1/2)/n),(2*n - 3),(-1/2)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he2 := sourceProduct_4_row_2 hn hU hV hW
  have hb2 : sourceMonomial U V W ((-2),(3*n - 4),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he3 := sourceProduct_4_row_3 hn hU hV hW
  have hb3 : sourceMonomial U V W ((15/2 - 2/n),(0),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he4 := sourceProduct_4_row_4 hn hU hV hW
  have hb4 : sourceMonomial U V W ((7/2 - 1/n),(n - 2),(-1/2)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he5 := sourceProduct_4_row_5 hn hU hV hW
  have hb5 : sourceMonomial U V W (((n - 1)/(2*n)),(2*n - 3),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he : (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))*(sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0))*(sourceMonomial U V W (-1/2,0,0)) = 1*sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0))+1*sourceMonomial U V W (((n - 1/2)/n),(2*n - 3),(-1/2))+1*sourceMonomial U V W ((-2),(3*n - 4),(0))+1*sourceMonomial U V W ((15/2 - 2/n),(0),(0))+1*sourceMonomial U V W ((7/2 - 1/n),(n - 2),(-1/2))+1*sourceMonomial U V W (((n - 1)/(2*n)),(2*n - 3),(0)) := by
    linear_combination - 1*he0 - 1*he1 - 1*he2 - 1*he3 - 1*he4 - 1*he5
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5]


private theorem sourceProduct_5_row_0 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((3 - 1/n),(n - 2),(0)) = sourceMonomial U V W (-3/2,n-2,0)*sourceMonomial U V W (2*c2+3,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((3 - 1/n),(n - 2),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(2*c2+3)+(-1/2),(n-2)+(0)+(0),(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_5_row_1 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W (((n - 1/2)/n),(2*n - 3),(-1/2)) = sourceMonomial U V W (-3/2,n-2,0)*sourceMonomial U V W (c2+2,n-1,-1/2)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : ((((n - 1/2)/n),(2*n - 3),(-1/2)) : ℝ × ℝ × ℝ) = ((-3/2)+(c2+2)+(-1/2),(n-2)+(n-1)+(0),(0)+(-1/2)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_5_row_2 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((-2),(3*n - 4),(0)) = sourceMonomial U V W (-3/2,n-2,0)*sourceMonomial U V W (0,2*n-2,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((-2),(3*n - 4),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(0)+(-1/2),(n-2)+(2*n-2)+(0),(0)+(0)+(0)) := by
    ext <;> ring
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_5_row_3 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((15/2 - 2/n),(0),(0)) = sourceMonomial U V W (2*c2+1,0,0)*sourceMonomial U V W (2*c2+3,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((15/2 - 2/n),(0),(0)) : ℝ × ℝ × ℝ) = ((2*c2+1)+(2*c2+3)+(-1/2),(0)+(0)+(0),(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_5_row_4 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W (((11*n - 3)/(2*n)),(n - 1),(-1/2)) = sourceMonomial U V W (2*c2+1,0,0)*sourceMonomial U V W (c2+2,n-1,-1/2)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : ((((11*n - 3)/(2*n)),(n - 1),(-1/2)) : ℝ × ℝ × ℝ) = ((2*c2+1)+(c2+2)+(-1/2),(0)+(n-1)+(0),(0)+(-1/2)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_5_row_5 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((5/2 - 1/n),(2*n - 2),(0)) = sourceMonomial U V W (2*c2+1,0,0)*sourceMonomial U V W (0,2*n-2,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((5/2 - 1/n),(2*n - 2),(0)) : ℝ × ℝ × ℝ) = ((2*c2+1)+(0)+(-1/2),(0)+(2*n-2)+(0),(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

/-- Graph node H4-RII#exponent-bookkeeping, product 6/13
(H4MG-CLOSE L31–45,52 and section 1.4): insert the printed factor
monomials into this source product. Every expanded monomial is in
the existing source list; multiplicities are retained in the bound. -/
theorem h4Rii_product_5 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    (sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0))*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))*(sourceMonomial U V W (-1/2,0,0)) ≤
      6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have he0 := sourceProduct_5_row_0 hn hU hV hW
  have hb0 : sourceMonomial U V W ((3 - 1/n),(n - 2),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he1 := sourceProduct_5_row_1 hn hU hV hW
  have hb1 : sourceMonomial U V W (((n - 1/2)/n),(2*n - 3),(-1/2)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he2 := sourceProduct_5_row_2 hn hU hV hW
  have hb2 : sourceMonomial U V W ((-2),(3*n - 4),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he3 := sourceProduct_5_row_3 hn hU hV hW
  have hb3 : sourceMonomial U V W ((15/2 - 2/n),(0),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he4 := sourceProduct_5_row_4 hn hU hV hW
  have hb4 : sourceMonomial U V W (((11*n - 3)/(2*n)),(n - 1),(-1/2)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he5 := sourceProduct_5_row_5 hn hU hV hW
  have hb5 : sourceMonomial U V W ((5/2 - 1/n),(2*n - 2),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he : (sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0))*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))*(sourceMonomial U V W (-1/2,0,0)) = 1*sourceMonomial U V W ((3 - 1/n),(n - 2),(0))+1*sourceMonomial U V W (((n - 1/2)/n),(2*n - 3),(-1/2))+1*sourceMonomial U V W ((-2),(3*n - 4),(0))+1*sourceMonomial U V W ((15/2 - 2/n),(0),(0))+1*sourceMonomial U V W (((11*n - 3)/(2*n)),(n - 1),(-1/2))+1*sourceMonomial U V W ((5/2 - 1/n),(2*n - 2),(0)) := by
    linear_combination - 1*he0 - 1*he1 - 1*he2 - 1*he3 - 1*he4 - 1*he5
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5]


private theorem sourceProduct_6_row_0 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((5 - 3/(2*n)),(n - 1),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(c2+2)+(c2+2)+(c2+2)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2),(n-1)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_6_row_1 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((2 - 1/n),(3*n - 2),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((2 - 1/n),(3*n - 2),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(c2+2)+(c2+2)+(0)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2),(n-1)+(0)+(0)+(2*n-1)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_6_row_2 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W (((-n - 1/2)/n),(5*n - 3),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : ((((-n - 1/2)/n),(5*n - 3),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(c2+2)+(0)+(0)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2),(n-1)+(0)+(2*n-1)+(2*n-1)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_6_row_3 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((-4),(7*n - 4),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((-4),(7*n - 4),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(0)+(0)+(0)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2),(n-1)+(2*n-1)+(2*n-1)+(2*n-1)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> ring
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_6_row_4 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((15/2 - 2/n),(0),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((15/2 - 2/n),(0),(0)) : ℝ × ℝ × ℝ) = ((c2)+(c2+2)+(c2+2)+(c2+2)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_6_row_5 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((3*(3*n - 1)/(2*n)),(2*n - 1),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((3*(3*n - 1)/(2*n)),(2*n - 1),(0)) : ℝ × ℝ × ℝ) = ((c2)+(c2+2)+(c2+2)+(0)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2),(0)+(0)+(0)+(2*n-1)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_6_row_6 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((3/2 - 1/n),(4*n - 2),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((3/2 - 1/n),(4*n - 2),(0)) : ℝ × ℝ × ℝ) = ((c2)+(c2+2)+(0)+(0)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2),(0)+(0)+(2*n-1)+(2*n-1)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_6_row_7 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W (((-3*n - 1)/(2*n)),(6*n - 3),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : ((((-3*n - 1)/(2*n)),(6*n - 3),(0)) : ℝ × ℝ × ℝ) = ((c2)+(0)+(0)+(0)+(-1/2)+(-1/2)+(-1/2)+(-1/2)+(-1/2),(0)+(2*n-1)+(2*n-1)+(2*n-1)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

/-- Graph node H4-RII#exponent-bookkeeping, product 7/13
(H4MG-CLOSE L31–45,52 and section 1.4): insert the printed factor
monomials into this source product. Every expanded monomial is in
the existing source list; multiplicities are retained in the bound. -/
theorem h4Rii_product_6 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0)) ≤
      16*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have he0 := sourceProduct_6_row_0 hn hU hV hW
  have hb0 : sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he1 := sourceProduct_6_row_1 hn hU hV hW
  have hb1 : sourceMonomial U V W ((2 - 1/n),(3*n - 2),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he2 := sourceProduct_6_row_2 hn hU hV hW
  have hb2 : sourceMonomial U V W (((-n - 1/2)/n),(5*n - 3),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he3 := sourceProduct_6_row_3 hn hU hV hW
  have hb3 : sourceMonomial U V W ((-4),(7*n - 4),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he4 := sourceProduct_6_row_4 hn hU hV hW
  have hb4 : sourceMonomial U V W ((15/2 - 2/n),(0),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he5 := sourceProduct_6_row_5 hn hU hV hW
  have hb5 : sourceMonomial U V W ((3*(3*n - 1)/(2*n)),(2*n - 1),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he6 := sourceProduct_6_row_6 hn hU hV hW
  have hb6 : sourceMonomial U V W ((3/2 - 1/n),(4*n - 2),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he7 := sourceProduct_6_row_7 hn hU hV hW
  have hb7 : sourceMonomial U V W (((-3*n - 1)/(2*n)),(6*n - 3),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he : (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0)) = 1*sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0))+3*sourceMonomial U V W ((2 - 1/n),(3*n - 2),(0))+3*sourceMonomial U V W (((-n - 1/2)/n),(5*n - 3),(0))+1*sourceMonomial U V W ((-4),(7*n - 4),(0))+1*sourceMonomial U V W ((15/2 - 2/n),(0),(0))+3*sourceMonomial U V W ((3*(3*n - 1)/(2*n)),(2*n - 1),(0))+3*sourceMonomial U V W ((3/2 - 1/n),(4*n - 2),(0))+1*sourceMonomial U V W (((-3*n - 1)/(2*n)),(6*n - 3),(0)) := by
    linear_combination - 1*he0 - 3*he1 - 3*he2 - 1*he3 - 1*he4 - 3*he5 - 3*he6 - 1*he7
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7]


private theorem sourceProduct_7_row_0 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (2*c2+3,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((5 - 3/(2*n)),(n - 1),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(c2+2)+(2*c2+3)+(-1/2)+(-1/2)+(-1/2),(n-1)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_1 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((3 - 1/n),(2*n - 2),(-1/2)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (c2+2,n-1,-1/2)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((3 - 1/n),(2*n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((-3/2)+(c2+2)+(c2+2)+(-1/2)+(-1/2)+(-1/2),(n-1)+(0)+(n-1)+(0)+(0)+(0),(0)+(0)+(-1/2)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_2 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((-1/(2*n)),(3*n - 3),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (0,2*n-2,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((-1/(2*n)),(3*n - 3),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(c2+2)+(0)+(-1/2)+(-1/2)+(-1/2),(n-1)+(0)+(2*n-2)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_3 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((2 - 1/n),(3*n - 2),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (2*c2+3,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((2 - 1/n),(3*n - 2),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(0)+(2*c2+3)+(-1/2)+(-1/2)+(-1/2),(n-1)+(2*n-1)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_4 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((-1/(2*n)),(4*n - 3),(-1/2)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (c2+2,n-1,-1/2)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((-1/(2*n)),(4*n - 3),(-1/2)) : ℝ × ℝ × ℝ) = ((-3/2)+(0)+(c2+2)+(-1/2)+(-1/2)+(-1/2),(n-1)+(2*n-1)+(n-1)+(0)+(0)+(0),(0)+(0)+(-1/2)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_5 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((-3),(5*n - 4),(0)) = sourceMonomial U V W (-3/2,n-1,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (0,2*n-2,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((-3),(5*n - 4),(0)) : ℝ × ℝ × ℝ) = ((-3/2)+(0)+(0)+(-1/2)+(-1/2)+(-1/2),(n-1)+(2*n-1)+(2*n-2)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> ring
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_6 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((15/2 - 2/n),(0),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (2*c2+3,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((15/2 - 2/n),(0),(0)) : ℝ × ℝ × ℝ) = ((c2)+(c2+2)+(2*c2+3)+(-1/2)+(-1/2)+(-1/2),(0)+(0)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_7 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W (((11*n - 3)/(2*n)),(n - 1),(-1/2)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (c2+2,n-1,-1/2)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : ((((11*n - 3)/(2*n)),(n - 1),(-1/2)) : ℝ × ℝ × ℝ) = ((c2)+(c2+2)+(c2+2)+(-1/2)+(-1/2)+(-1/2),(0)+(0)+(n-1)+(0)+(0)+(0),(0)+(0)+(-1/2)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_8 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((5/2 - 1/n),(2*n - 2),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (c2+2,0,0)*sourceMonomial U V W (0,2*n-2,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((5/2 - 1/n),(2*n - 2),(0)) : ℝ × ℝ × ℝ) = ((c2)+(c2+2)+(0)+(-1/2)+(-1/2)+(-1/2),(0)+(0)+(2*n-2)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_9 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((3*(3*n - 1)/(2*n)),(2*n - 1),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (2*c2+3,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((3*(3*n - 1)/(2*n)),(2*n - 1),(0)) : ℝ × ℝ × ℝ) = ((c2)+(0)+(2*c2+3)+(-1/2)+(-1/2)+(-1/2),(0)+(2*n-1)+(0)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_10 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W ((5/2 - 1/n),(3*n - 2),(-1/2)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (c2+2,n-1,-1/2)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : (((5/2 - 1/n),(3*n - 2),(-1/2)) : ℝ × ℝ × ℝ) = ((c2)+(0)+(c2+2)+(-1/2)+(-1/2)+(-1/2),(0)+(2*n-1)+(n-1)+(0)+(0)+(0),(0)+(0)+(-1/2)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

private theorem sourceProduct_7_row_11 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    sourceMonomial U V W (((-n - 1)/(2*n)),(4*n - 3),(0)) = sourceMonomial U V W (c2,0,0)*sourceMonomial U V W (0,2*n-1,0)*sourceMonomial U V W (0,2*n-2,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0)*sourceMonomial U V W (-1/2,0,0) := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have ht : ((((-n - 1)/(2*n)),(4*n - 3),(0)) : ℝ × ℝ × ℝ) = ((c2)+(0)+(0)+(-1/2)+(-1/2)+(-1/2),(0)+(2*n-1)+(2*n-2)+(0)+(0)+(0),(0)+(0)+(0)+(0)+(0)+(0)) := by
    ext <;> first | ring1 | (dsimp [c2]; field_simp [hn.ne']; ring)
  rw [ht]
  simp only [sourceMonomial, Real.rpow_add hU, Real.rpow_add hV, Real.rpow_add hW]
  ring

/-- Graph node H4-RII#exponent-bookkeeping, product 8/13
(H4MG-CLOSE L31–45,52 and section 1.4): insert the printed factor
monomials into this source product. Every expanded monomial is in
the existing source list; multiplicities are retained in the bound. -/
theorem h4Rii_product_7 {n U V W : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) :
    let c2 := (2*n-1)/(2*n)
    (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0)) ≤
      12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  let c2 : ℝ := (2*n-1)/(2*n)
  dsimp only
  have he0 := sourceProduct_7_row_0 hn hU hV hW
  have hb0 : sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he1 := sourceProduct_7_row_1 hn hU hV hW
  have hb1 : sourceMonomial U V W ((3 - 1/n),(2*n - 2),(-1/2)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he2 := sourceProduct_7_row_2 hn hU hV hW
  have hb2 : sourceMonomial U V W ((-1/(2*n)),(3*n - 3),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he3 := sourceProduct_7_row_3 hn hU hV hW
  have hb3 : sourceMonomial U V W ((2 - 1/n),(3*n - 2),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he4 := sourceProduct_7_row_4 hn hU hV hW
  have hb4 : sourceMonomial U V W ((-1/(2*n)),(4*n - 3),(-1/2)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he5 := sourceProduct_7_row_5 hn hU hV hW
  have hb5 : sourceMonomial U V W ((-3),(5*n - 4),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he6 := sourceProduct_7_row_6 hn hU hV hW
  have hb6 : sourceMonomial U V W ((15/2 - 2/n),(0),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he7 := sourceProduct_7_row_7 hn hU hV hW
  have hb7 : sourceMonomial U V W (((11*n - 3)/(2*n)),(n - 1),(-1/2)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he8 := sourceProduct_7_row_8 hn hU hV hW
  have hb8 : sourceMonomial U V W ((5/2 - 1/n),(2*n - 2),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he9 := sourceProduct_7_row_9 hn hU hV hW
  have hb9 : sourceMonomial U V W ((3*(3*n - 1)/(2*n)),(2*n - 1),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he10 := sourceProduct_7_row_10 hn hU hV hW
  have hb10 : sourceMonomial U V W ((5/2 - 1/n),(3*n - 2),(-1/2)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he11 := sourceProduct_7_row_11 hn hU hV hW
  have hb11 : sourceMonomial U V W (((-n - 1)/(2*n)),(4*n - 3),(0)) ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum :=
    h4Rii_single_monomial_le hU.le hV.le hW.le (by simp [h4RiiMonomials])
  have he : (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0))*(sourceMonomial U V W (-1/2,0,0)) = 1*sourceMonomial U V W ((5 - 3/(2*n)),(n - 1),(0))+1*sourceMonomial U V W ((3 - 1/n),(2*n - 2),(-1/2))+1*sourceMonomial U V W ((-1/(2*n)),(3*n - 3),(0))+1*sourceMonomial U V W ((2 - 1/n),(3*n - 2),(0))+1*sourceMonomial U V W ((-1/(2*n)),(4*n - 3),(-1/2))+1*sourceMonomial U V W ((-3),(5*n - 4),(0))+1*sourceMonomial U V W ((15/2 - 2/n),(0),(0))+1*sourceMonomial U V W (((11*n - 3)/(2*n)),(n - 1),(-1/2))+1*sourceMonomial U V W ((5/2 - 1/n),(2*n - 2),(0))+1*sourceMonomial U V W ((3*(3*n - 1)/(2*n)),(2*n - 1),(0))+1*sourceMonomial U V W ((5/2 - 1/n),(3*n - 2),(-1/2))+1*sourceMonomial U V W (((-n - 1)/(2*n)),(4*n - 3),(0)) := by
    linear_combination - 1*he0 - 1*he1 - 1*he2 - 1*he3 - 1*he4 - 1*he5 - 1*he6 - 1*he7 - 1*he8 - 1*he9 - 1*he10 - 1*he11
  rw [he]
  linarith only [hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11]

end CriticalCollapse.H4Glue
