module

public import CriticalCollapse.Proofs.C3Fwd.RegionIISourceExpansion
public import CriticalCollapse.Proofs.C3Fwd.RegionIIMonomialProductsB
public import CriticalCollapse.Proofs.C3Fwd.ExteriorTraceCalculus

@[expose] public section
namespace CriticalCollapse.C3Fwd

-- Product bounds from the source factor weights.
section
open Upg277

private theorem factorProduct_0 {n U V W C pu r4 z : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |pu| ≤ C*(sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0)) →
    |r4| ≤ C*(sourceMonomial U V W (4*c2+5,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) →
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |(1/2:ℝ)*pu*r4*z| ≤ ((1/2:ℝ)*6)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hpu hr4 hz
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fpu := (sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0))
  have hFpu : 0 ≤ Fpu := by dsimp [Fpu]; unfold sourceMonomial; positivity
  let Fr4 := (sourceMonomial U V W (4*c2+5,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))
  have hFr4 : 0 ≤ Fr4 := by dsimp [Fr4]; unfold sourceMonomial; positivity
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  have ht0 : |(1/2:ℝ)*pu*r4*z| ≤ (1/2:ℝ)*C^3*(Fpu*Fr4*Fz) := by
    calc |(1/2:ℝ)*pu*r4*z| = (1/2:ℝ)* |pu| * |r4| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (1/2:ℝ)*(C*Fpu)*(C*Fr4)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp0 : Fpu*Fr4*Fz ≤ 6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_0 hn hU hV hW
  calc |(1/2:ℝ)*pu*r4*z| ≤ (1/2:ℝ)*C^3*(Fpu*Fr4*Fz) := ht0
    _ ≤ (1/2:ℝ)*C^12*(Fpu*Fr4*Fz) := by gcongr; norm_num
    _ ≤ (1/2:ℝ)*C^12*(6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp0 (by positivity)
    _ = _ := by ring


private theorem factorProduct_1 {n U V W C z r1 puvv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |puvv| ≤ C*(sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0)) →
    |(2:ℝ)*puvv*r1*r1*z*z*z| ≤ ((2:ℝ)*8)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hz hr1 hpuvv
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  let Fpuvv := (sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0))
  have hFpuvv : 0 ≤ Fpuvv := by dsimp [Fpuvv]; unfold sourceMonomial; positivity
  have ht1 : |(2:ℝ)*puvv*r1*r1*z*z*z| ≤ (2:ℝ)*C^6*(Fpuvv*Fr1*Fr1*Fz*Fz*Fz) := by
    calc |(2:ℝ)*puvv*r1*r1*z*z*z| = (2:ℝ)* |puvv| * |r1| * |r1| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (2:ℝ)*(C*Fpuvv)*(C*Fr1)*(C*Fr1)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp1 : Fpuvv*Fr1*Fr1*Fz*Fz*Fz ≤ 8*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_1 hn hU hV hW
  calc |(2:ℝ)*puvv*r1*r1*z*z*z| ≤ (2:ℝ)*C^6*(Fpuvv*Fr1*Fr1*Fz*Fz*Fz) := ht1
    _ ≤ (2:ℝ)*C^12*(Fpuvv*Fr1*Fr1*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (2:ℝ)*C^12*(8*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp1 (by positivity)
    _ = _ := by ring


private theorem factorProduct_2 {n U V W C pu z r1 : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |pu| ≤ C*(sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0)) →
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z| ≤ ((15/16:ℝ)*32)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hpu hz hr1
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fpu := (sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0))
  have hFpu : 0 ≤ Fpu := by dsimp [Fpu]; unfold sourceMonomial; positivity
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  have ht2 : |(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z| ≤ (15/16:ℝ)*C^12*(Fpu*Fr1*Fr1*Fr1*Fr1*Fz*Fz*Fz*Fz*Fz*Fz*Fz) := by
    calc |(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z| = (15/16:ℝ)* |pu| * |r1| * |r1| * |r1| * |r1| * |z| * |z| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (15/16:ℝ)*(C*Fpu)*(C*Fr1)*(C*Fr1)*(C*Fr1)*(C*Fr1)*(C*Fz)*(C*Fz)*(C*Fz)*(C*Fz)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp2 : Fpu*Fr1*Fr1*Fr1*Fr1*Fz*Fz*Fz*Fz*Fz*Fz*Fz ≤ 32*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_2 hn hU hV hW
  calc |(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z| ≤ (15/16:ℝ)*C^12*(Fpu*Fr1*Fr1*Fr1*Fr1*Fz*Fz*Fz*Fz*Fz*Fz*Fz) := ht2
    _ ≤ (15/16:ℝ)*C^12*(Fpu*Fr1*Fr1*Fr1*Fr1*Fz*Fz*Fz*Fz*Fz*Fz*Fz) := by exact le_rfl
    _ ≤ (15/16:ℝ)*C^12*(32*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp2 (by positivity)
    _ = _ := by ring


private theorem factorProduct_3 {n U V W C pu z r2 : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |pu| ≤ C*(sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0)) →
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r2| ≤ C*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0)) →
    |(3/4:ℝ)*pu*r2*r2*z*z*z| ≤ ((3/4:ℝ)*18)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hpu hz hr2
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fpu := (sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0))
  have hFpu : 0 ≤ Fpu := by dsimp [Fpu]; unfold sourceMonomial; positivity
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr2 := (sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))
  have hFr2 : 0 ≤ Fr2 := by dsimp [Fr2]; unfold sourceMonomial; positivity
  have ht3 : |(3/4:ℝ)*pu*r2*r2*z*z*z| ≤ (3/4:ℝ)*C^6*(Fpu*Fr2*Fr2*Fz*Fz*Fz) := by
    calc |(3/4:ℝ)*pu*r2*r2*z*z*z| = (3/4:ℝ)* |pu| * |r2| * |r2| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (3/4:ℝ)*(C*Fpu)*(C*Fr2)*(C*Fr2)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp3 : Fpu*Fr2*Fr2*Fz*Fz*Fz ≤ 18*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_3 hn hU hV hW
  calc |(3/4:ℝ)*pu*r2*r2*z*z*z| ≤ (3/4:ℝ)*C^6*(Fpu*Fr2*Fr2*Fz*Fz*Fz) := ht3
    _ ≤ (3/4:ℝ)*C^12*(Fpu*Fr2*Fr2*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (3/4:ℝ)*C^12*(18*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp3 (by positivity)
    _ = _ := by ring


private theorem factorProduct_4 {n U V W C z r3 puv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r3| ≤ C*(sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0)) →
    |puv| ≤ C*(sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0)) →
    |(3/2:ℝ)*puv*r3*z| ≤ ((3/2:ℝ)*6)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hz hr3 hpuv
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr3 := (sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0))
  have hFr3 : 0 ≤ Fr3 := by dsimp [Fr3]; unfold sourceMonomial; positivity
  let Fpuv := (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))
  have hFpuv : 0 ≤ Fpuv := by dsimp [Fpuv]; unfold sourceMonomial; positivity
  have ht4 : |(3/2:ℝ)*puv*r3*z| ≤ (3/2:ℝ)*C^3*(Fpuv*Fr3*Fz) := by
    calc |(3/2:ℝ)*puv*r3*z| = (3/2:ℝ)* |puv| * |r3| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (3/2:ℝ)*(C*Fpuv)*(C*Fr3)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp4 : Fpuv*Fr3*Fz ≤ 6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_4 hn hU hV hW
  calc |(3/2:ℝ)*puv*r3*z| ≤ (3/2:ℝ)*C^3*(Fpuv*Fr3*Fz) := ht4
    _ ≤ (3/2:ℝ)*C^12*(Fpuv*Fr3*Fz) := by gcongr; norm_num
    _ ≤ (3/2:ℝ)*C^12*(6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp4 (by positivity)
    _ = _ := by ring


private theorem factorProduct_5 {n U V W C z r2 puvv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r2| ≤ C*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0)) →
    |puvv| ≤ C*(sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0)) →
    |(3/2:ℝ)*puvv*r2*z| ≤ ((3/2:ℝ)*6)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hz hr2 hpuvv
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr2 := (sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))
  have hFr2 : 0 ≤ Fr2 := by dsimp [Fr2]; unfold sourceMonomial; positivity
  let Fpuvv := (sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0))
  have hFpuvv : 0 ≤ Fpuvv := by dsimp [Fpuvv]; unfold sourceMonomial; positivity
  have ht5 : |(3/2:ℝ)*puvv*r2*z| ≤ (3/2:ℝ)*C^3*(Fpuvv*Fr2*Fz) := by
    calc |(3/2:ℝ)*puvv*r2*z| = (3/2:ℝ)* |puvv| * |r2| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (3/2:ℝ)*(C*Fpuvv)*(C*Fr2)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp5 : Fpuvv*Fr2*Fz ≤ 6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_5 hn hU hV hW
  calc |(3/2:ℝ)*puvv*r2*z| ≤ (3/2:ℝ)*C^3*(Fpuvv*Fr2*Fz) := ht5
    _ ≤ (3/2:ℝ)*C^12*(Fpuvv*Fr2*Fz) := by gcongr; norm_num
    _ ≤ (3/2:ℝ)*C^12*(6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp5 (by positivity)
    _ = _ := by ring


private theorem factorProduct_6 {n U V W C z r1 puv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |puv| ≤ C*(sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0)) →
    |(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z| ≤ ((9/8:ℝ)*16)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hz hr1 hpuv
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  let Fpuv := (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))
  have hFpuv : 0 ≤ Fpuv := by dsimp [Fpuv]; unfold sourceMonomial; positivity
  have ht6 : |(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z| ≤ (9/8:ℝ)*C^9*(Fpuv*Fr1*Fr1*Fr1*Fz*Fz*Fz*Fz*Fz) := by
    calc |(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z| = (9/8:ℝ)* |puv| * |r1| * |r1| * |r1| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (9/8:ℝ)*(C*Fpuv)*(C*Fr1)*(C*Fr1)*(C*Fr1)*(C*Fz)*(C*Fz)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp6 : Fpuv*Fr1*Fr1*Fr1*Fz*Fz*Fz*Fz*Fz ≤ 16*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_6 hn hU hV hW
  calc |(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z| ≤ (9/8:ℝ)*C^9*(Fpuv*Fr1*Fr1*Fr1*Fz*Fz*Fz*Fz*Fz) := ht6
    _ ≤ (9/8:ℝ)*C^12*(Fpuv*Fr1*Fr1*Fr1*Fz*Fz*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (9/8:ℝ)*C^12*(16*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp6 (by positivity)
    _ = _ := by ring


private theorem factorProduct_7 {n U V W C z r1 r2 puv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |r2| ≤ C*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0)) →
    |puv| ≤ C*(sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0)) →
    |(13/4:ℝ)*puv*r1*r2*z*z*z| ≤ ((13/4:ℝ)*12)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hz hr1 hr2 hpuv
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  let Fr2 := (sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))
  have hFr2 : 0 ≤ Fr2 := by dsimp [Fr2]; unfold sourceMonomial; positivity
  let Fpuv := (sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))
  have hFpuv : 0 ≤ Fpuv := by dsimp [Fpuv]; unfold sourceMonomial; positivity
  have ht7 : |(13/4:ℝ)*puv*r1*r2*z*z*z| ≤ (13/4:ℝ)*C^6*(Fpuv*Fr1*Fr2*Fz*Fz*Fz) := by
    calc |(13/4:ℝ)*puv*r1*r2*z*z*z| = (13/4:ℝ)* |puv| * |r1| * |r2| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (13/4:ℝ)*(C*Fpuv)*(C*Fr1)*(C*Fr2)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp7 : Fpuv*Fr1*Fr2*Fz*Fz*Fz ≤ 12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_7 hn hU hV hW
  calc |(13/4:ℝ)*puv*r1*r2*z*z*z| ≤ (13/4:ℝ)*C^6*(Fpuv*Fr1*Fr2*Fz*Fz*Fz) := ht7
    _ ≤ (13/4:ℝ)*C^12*(Fpuv*Fr1*Fr2*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (13/4:ℝ)*C^12*(12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp7 (by positivity)
    _ = _ := by ring


private theorem factorProduct_8 {n U V W C pu z r1 r3 : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |pu| ≤ C*(sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0)) →
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |r3| ≤ C*(sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0)) →
    |(5/4:ℝ)*pu*r1*r3*z*z*z| ≤ ((5/4:ℝ)*12)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hpu hz hr1 hr3
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fpu := (sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0))
  have hFpu : 0 ≤ Fpu := by dsimp [Fpu]; unfold sourceMonomial; positivity
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  let Fr3 := (sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0))
  have hFr3 : 0 ≤ Fr3 := by dsimp [Fr3]; unfold sourceMonomial; positivity
  have ht8 : |(5/4:ℝ)*pu*r1*r3*z*z*z| ≤ (5/4:ℝ)*C^6*(Fpu*Fr1*Fr3*Fz*Fz*Fz) := by
    calc |(5/4:ℝ)*pu*r1*r3*z*z*z| = (5/4:ℝ)* |pu| * |r1| * |r3| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (5/4:ℝ)*(C*Fpu)*(C*Fr1)*(C*Fr3)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp8 : Fpu*Fr1*Fr3*Fz*Fz*Fz ≤ 12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_8 hn hU hV hW
  calc |(5/4:ℝ)*pu*r1*r3*z*z*z| ≤ (5/4:ℝ)*C^6*(Fpu*Fr1*Fr3*Fz*Fz*Fz) := ht8
    _ ≤ (5/4:ℝ)*C^12*(Fpu*Fr1*Fr3*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (5/4:ℝ)*C^12*(12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp8 (by positivity)
    _ = _ := by ring


private theorem factorProduct_9 {n U V W C z r1 ruv pvv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |ruv| ≤ C*(sourceMonomial U V W (c2+1,0,0)) →
    |pvv| ≤ C*(sourceMonomial U V W (-1/2,n-2,0)+sourceMonomial U V W (2*c2+2,0,0)) →
    |(1/2:ℝ)*pvv*r1*ruv*z*z*z| ≤ ((1/2:ℝ)*4)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hz hr1 hruv hpvv
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  let Fruv := (sourceMonomial U V W (c2+1,0,0))
  have hFruv : 0 ≤ Fruv := by dsimp [Fruv]; unfold sourceMonomial; positivity
  let Fpvv := (sourceMonomial U V W (-1/2,n-2,0)+sourceMonomial U V W (2*c2+2,0,0))
  have hFpvv : 0 ≤ Fpvv := by dsimp [Fpvv]; unfold sourceMonomial; positivity
  have ht9 : |(1/2:ℝ)*pvv*r1*ruv*z*z*z| ≤ (1/2:ℝ)*C^6*(Fpvv*Fr1*Fruv*Fz*Fz*Fz) := by
    calc |(1/2:ℝ)*pvv*r1*ruv*z*z*z| = (1/2:ℝ)* |pvv| * |r1| * |ruv| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (1/2:ℝ)*(C*Fpvv)*(C*Fr1)*(C*Fruv)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp9 : Fpvv*Fr1*Fruv*Fz*Fz*Fz ≤ 4*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_9 hn hU hV hW
  calc |(1/2:ℝ)*pvv*r1*ruv*z*z*z| ≤ (1/2:ℝ)*C^6*(Fpvv*Fr1*Fruv*Fz*Fz*Fz) := ht9
    _ ≤ (1/2:ℝ)*C^12*(Fpvv*Fr1*Fruv*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (1/2:ℝ)*C^12*(4*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp9 (by positivity)
    _ = _ := by ring


private theorem factorProduct_10 {n U V W C z r1 ruvv pv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |ruvv| ≤ C*(sourceMonomial U V W (2*c2+2,0,0)+sourceMonomial U V W (c2+1,n-1,-1/2)) →
    |pv| ≤ C*(sourceMonomial U V W (-1/2,n-1,0)+sourceMonomial U V W (c2+1,0,0)) →
    |(1/4:ℝ)*pv*r1*ruvv*z*z*z| ≤ ((1/4:ℝ)*8)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hz hr1 hruvv hpv
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  let Fruvv := (sourceMonomial U V W (2*c2+2,0,0)+sourceMonomial U V W (c2+1,n-1,-1/2))
  have hFruvv : 0 ≤ Fruvv := by dsimp [Fruvv]; unfold sourceMonomial; positivity
  let Fpv := (sourceMonomial U V W (-1/2,n-1,0)+sourceMonomial U V W (c2+1,0,0))
  have hFpv : 0 ≤ Fpv := by dsimp [Fpv]; unfold sourceMonomial; positivity
  have ht10 : |(1/4:ℝ)*pv*r1*ruvv*z*z*z| ≤ (1/4:ℝ)*C^6*(Fpv*Fr1*Fruvv*Fz*Fz*Fz) := by
    calc |(1/4:ℝ)*pv*r1*ruvv*z*z*z| = (1/4:ℝ)* |pv| * |r1| * |ruvv| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (1/4:ℝ)*(C*Fpv)*(C*Fr1)*(C*Fruvv)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp10 : Fpv*Fr1*Fruvv*Fz*Fz*Fz ≤ 8*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_10 hn hU hV hW
  calc |(1/4:ℝ)*pv*r1*ruvv*z*z*z| ≤ (1/4:ℝ)*C^6*(Fpv*Fr1*Fruvv*Fz*Fz*Fz) := ht10
    _ ≤ (1/4:ℝ)*C^12*(Fpv*Fr1*Fruvv*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (1/4:ℝ)*C^12*(8*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp10 (by positivity)
    _ = _ := by ring


private theorem factorProduct_11 {n U V W C z r1 ru pvvv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |ru| ≤ C*(sourceMonomial U V W (0,0,0)) →
    |pvvv| ≤ C*(sourceMonomial U V W (3*c2+3,0,0)+sourceMonomial U V W (-1/2,n-3,0)+sourceMonomial U V W (c2+1,n-2,-1/2)) →
    |(1/4:ℝ)*pvvv*r1*ru*z*z*z| ≤ ((1/4:ℝ)*6)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hz hr1 hru hpvvv
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  let Fru := (sourceMonomial U V W (0,0,0))
  have hFru : 0 ≤ Fru := by dsimp [Fru]; unfold sourceMonomial; positivity
  let Fpvvv := (sourceMonomial U V W (3*c2+3,0,0)+sourceMonomial U V W (-1/2,n-3,0)+sourceMonomial U V W (c2+1,n-2,-1/2))
  have hFpvvv : 0 ≤ Fpvvv := by dsimp [Fpvvv]; unfold sourceMonomial; positivity
  have ht11 : |(1/4:ℝ)*pvvv*r1*ru*z*z*z| ≤ (1/4:ℝ)*C^6*(Fpvvv*Fr1*Fru*Fz*Fz*Fz) := by
    calc |(1/4:ℝ)*pvvv*r1*ru*z*z*z| = (1/4:ℝ)* |pvvv| * |r1| * |ru| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (1/4:ℝ)*(C*Fpvvv)*(C*Fr1)*(C*Fru)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp11 : Fpvvv*Fr1*Fru*Fz*Fz*Fz ≤ 6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_11 hn hU hV hW
  calc |(1/4:ℝ)*pvvv*r1*ru*z*z*z| ≤ (1/4:ℝ)*C^6*(Fpvvv*Fr1*Fru*Fz*Fz*Fz) := ht11
    _ ≤ (1/4:ℝ)*C^12*(Fpvvv*Fr1*Fru*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (1/4:ℝ)*C^12*(6*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp11 (by positivity)
    _ = _ := by ring


private theorem factorProduct_12 {n U V W C pu z r1 r2 : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |pu| ≤ C*(sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0)) →
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |r2| ≤ C*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0)) →
    |(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| ≤ ((9/4:ℝ)*24)*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hpu hz hr1 hr2
  let c2 : ℝ := (2*n-1)/(2*n)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  let Fpu := (sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0))
  have hFpu : 0 ≤ Fpu := by dsimp [Fpu]; unfold sourceMonomial; positivity
  let Fz := (sourceMonomial U V W (-1/2,0,0))
  have hFz : 0 ≤ Fz := by dsimp [Fz]; unfold sourceMonomial; positivity
  let Fr1 := (sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))
  have hFr1 : 0 ≤ Fr1 := by dsimp [Fr1]; unfold sourceMonomial; positivity
  let Fr2 := (sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))
  have hFr2 : 0 ≤ Fr2 := by dsimp [Fr2]; unfold sourceMonomial; positivity
  have ht12 : |(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| ≤ (9/4:ℝ)*C^9*(Fpu*Fr1*Fr1*Fr2*Fz*Fz*Fz*Fz*Fz) := by
    calc |(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| = (9/4:ℝ)* |pu| * |r1| * |r1| * |r2| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]; norm_num
      _ ≤ (9/4:ℝ)*(C*Fpu)*(C*Fr1)*(C*Fr1)*(C*Fr2)*(C*Fz)*(C*Fz)*(C*Fz)*(C*Fz)*(C*Fz) := by gcongr
      _ = _ := by ring
  have hp12 : Fpu*Fr1*Fr1*Fr2*Fz*Fz*Fz*Fz*Fz ≤ 24*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := h4Rii_product_12 hn hU hV hW
  calc |(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| ≤ (9/4:ℝ)*C^9*(Fpu*Fr1*Fr1*Fr2*Fz*Fz*Fz*Fz*Fz) := ht12
    _ ≤ (9/4:ℝ)*C^12*(Fpu*Fr1*Fr1*Fr2*Fz*Fz*Fz*Fz*Fz) := by gcongr; norm_num
    _ ≤ (9/4:ℝ)*C^12*(24*((h4RiiMonomials n).map (sourceMonomial U V W)).sum) := mul_le_mul_of_nonneg_left hp12 (by positivity)
    _ = _ := by ring

/-- Graph node H4-RII#exponent-bookkeeping, physical factor substitution
(H4MG-CLOSE L31–45,52): the fourteen printed derivative-factor bounds
dominate all thirteen commuted-source products by the 48-monomial sum.
The coefficient depends only on their common bound C, before U,V,W. -/
theorem h4Rii_factor_majorant {n U V W C pu r4 z r1 r2 r3 ru ruv ruvv pv puv pvv puvv pvvv : ℝ}
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 1 ≤ C) :
    let c2 := (2*n-1)/(2*n)
    |pu| ≤ C*(sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0)) →
    |r4| ≤ C*(sourceMonomial U V W (4*c2+5,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) →
    |z| ≤ C*(sourceMonomial U V W (-1/2,0,0)) →
    |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0)) →
    |r2| ≤ C*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0)) →
    |r3| ≤ C*(sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0)) →
    |ru| ≤ C*(sourceMonomial U V W (0,0,0)) →
    |ruv| ≤ C*(sourceMonomial U V W (c2+1,0,0)) →
    |ruvv| ≤ C*(sourceMonomial U V W (2*c2+2,0,0)+sourceMonomial U V W (c2+1,n-1,-1/2)) →
    |pv| ≤ C*(sourceMonomial U V W (-1/2,n-1,0)+sourceMonomial U V W (c2+1,0,0)) →
    |puv| ≤ C*(sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0)) →
    |pvv| ≤ C*(sourceMonomial U V W (-1/2,n-2,0)+sourceMonomial U V W (2*c2+2,0,0)) →
    |puvv| ≤ C*(sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0)) →
    |pvvv| ≤ C*(sourceMonomial U V W (3*c2+3,0,0)+sourceMonomial U V W (-1/2,n-3,0)+sourceMonomial U V W (c2+1,n-2,-1/2)) →
    |(1/2:ℝ)*pu*r4*z-(2:ℝ)*puvv*r1*r1*z*z*z-(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z-(3/4:ℝ)*pu*r2*r2*z*z*z+(3/2:ℝ)*puv*r3*z+(3/2:ℝ)*puvv*r2*z+(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z-(13/4:ℝ)*puv*r1*r2*z*z*z-(5/4:ℝ)*pu*r1*r3*z*z*z-(1/2:ℝ)*pvv*r1*ruv*z*z*z-(1/4:ℝ)*pv*r1*ruvv*z*z*z-(1/4:ℝ)*pvvv*r1*ru*z*z*z+(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| ≤ 1000*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hpu hr4 hz hr1 hr2 hr3 hru hruv hruvv hpv hpuv hpvv hpuvv hpvvv
  have hb0 := factorProduct_0 hn hU hV hW hC hpu hr4 hz
  have hb1 := factorProduct_1 hn hU hV hW hC hz hr1 hpuvv
  have hb2 := factorProduct_2 hn hU hV hW hC hpu hz hr1
  have hb3 := factorProduct_3 hn hU hV hW hC hpu hz hr2
  have hb4 := factorProduct_4 hn hU hV hW hC hz hr3 hpuv
  have hb5 := factorProduct_5 hn hU hV hW hC hz hr2 hpuvv
  have hb6 := factorProduct_6 hn hU hV hW hC hz hr1 hpuv
  have hb7 := factorProduct_7 hn hU hV hW hC hz hr1 hr2 hpuv
  have hb8 := factorProduct_8 hn hU hV hW hC hpu hz hr1 hr3
  have hb9 := factorProduct_9 hn hU hV hW hC hz hr1 hruv hpvv
  have hb10 := factorProduct_10 hn hU hV hW hC hz hr1 hruvv hpv
  have hb11 := factorProduct_11 hn hU hV hW hC hz hr1 hru hpvvv
  have hb12 := factorProduct_12 hn hU hV hW hC hpu hz hr1 hr2
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hS : 0 ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum := List.sum_nonneg (by
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    unfold sourceMonomial; positivity)
  let t0 : ℝ := (1/2:ℝ)*pu*r4*z
  let t1 : ℝ := (2:ℝ)*puvv*r1*r1*z*z*z
  let t2 : ℝ := (15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z
  let t3 : ℝ := (3/4:ℝ)*pu*r2*r2*z*z*z
  let t4 : ℝ := (3/2:ℝ)*puv*r3*z
  let t5 : ℝ := (3/2:ℝ)*puvv*r2*z
  let t6 : ℝ := (9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z
  let t7 : ℝ := (13/4:ℝ)*puv*r1*r2*z*z*z
  let t8 : ℝ := (5/4:ℝ)*pu*r1*r3*z*z*z
  let t9 : ℝ := (1/2:ℝ)*pvv*r1*ruv*z*z*z
  let t10 : ℝ := (1/4:ℝ)*pv*r1*ruvv*z*z*z
  let t11 : ℝ := (1/4:ℝ)*pvvv*r1*ru*z*z*z
  let t12 : ℝ := (9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z
  have htri0 : |t0| ≤ |t0| := le_rfl
  have htri1 : |t0-t1| ≤ |t0|+|t1| :=
    (abs_sub (t0) t1).trans (add_le_add htri0 le_rfl)
  have htri2 : |t0-t1-t2| ≤ |t0|+|t1|+|t2| :=
    (abs_sub (t0-t1) t2).trans (add_le_add htri1 le_rfl)
  have htri3 : |t0-t1-t2-t3| ≤ |t0|+|t1|+|t2|+|t3| :=
    (abs_sub (t0-t1-t2) t3).trans (add_le_add htri2 le_rfl)
  have htri4 : |t0-t1-t2-t3+t4| ≤ |t0|+|t1|+|t2|+|t3|+|t4| :=
    (abs_add_le (t0-t1-t2-t3) t4).trans (add_le_add htri3 le_rfl)
  have htri5 : |t0-t1-t2-t3+t4+t5| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5| :=
    (abs_add_le (t0-t1-t2-t3+t4) t5).trans (add_le_add htri4 le_rfl)
  have htri6 : |t0-t1-t2-t3+t4+t5+t6| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6| :=
    (abs_add_le (t0-t1-t2-t3+t4+t5) t6).trans (add_le_add htri5 le_rfl)
  have htri7 : |t0-t1-t2-t3+t4+t5+t6-t7| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6) t7).trans (add_le_add htri6 le_rfl)
  have htri8 : |t0-t1-t2-t3+t4+t5+t6-t7-t8| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6-t7) t8).trans (add_le_add htri7 le_rfl)
  have htri9 : |t0-t1-t2-t3+t4+t5+t6-t7-t8-t9| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8|+|t9| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6-t7-t8) t9).trans (add_le_add htri8 le_rfl)
  have htri10 : |t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8|+|t9|+|t10| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6-t7-t8-t9) t10).trans (add_le_add htri9 le_rfl)
  have htri11 : |t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10-t11| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8|+|t9|+|t10|+|t11| :=
    (abs_sub (t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10) t11).trans (add_le_add htri10 le_rfl)
  have htri12 : |t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10-t11+t12| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6|+|t7|+|t8|+|t9|+|t10|+|t11|+|t12| :=
    (abs_add_le (t0-t1-t2-t3+t4+t5+t6-t7-t8-t9-t10-t11) t12).trans (add_le_add htri11 le_rfl)
  have htriangle : |(1/2:ℝ)*pu*r4*z-(2:ℝ)*puvv*r1*r1*z*z*z-(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z-(3/4:ℝ)*pu*r2*r2*z*z*z+(3/2:ℝ)*puv*r3*z+(3/2:ℝ)*puvv*r2*z+(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z-(13/4:ℝ)*puv*r1*r2*z*z*z-(5/4:ℝ)*pu*r1*r3*z*z*z-(1/2:ℝ)*pvv*r1*ruv*z*z*z-(1/4:ℝ)*pv*r1*ruvv*z*z*z-(1/4:ℝ)*pvvv*r1*ru*z*z*z+(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| ≤ |(1/2:ℝ)*pu*r4*z| + |(2:ℝ)*puvv*r1*r1*z*z*z| + |(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z| + |(3/4:ℝ)*pu*r2*r2*z*z*z| + |(3/2:ℝ)*puv*r3*z| + |(3/2:ℝ)*puvv*r2*z| + |(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z| + |(13/4:ℝ)*puv*r1*r2*z*z*z| + |(5/4:ℝ)*pu*r1*r3*z*z*z| + |(1/2:ℝ)*pvv*r1*ruv*z*z*z| + |(1/4:ℝ)*pv*r1*ruvv*z*z*z| + |(1/4:ℝ)*pvvv*r1*ru*z*z*z| + |(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z| := htri12
  linarith only [htriangle,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10,hb11,hb12,mul_nonneg (pow_nonneg hC0 12) hS]
end

-- The source majorant on the solution domain.
section
open Set Upg277

/-- Graph node H4-RII#exponent-bookkeeping, actual commuted source
(H4MG-CLOSE L31–45,52): apply the printed physical derivative bounds
to the genuine thirteen-product identity. The monomial majorant is
proved here, rather than supplied as a new premise. The only remaining
quantitative inputs are the B0-IN41 table and H4-R4II fourth-radius row. -/
theorem h4Rii_sourceMajorant_domain_of_inputs {D : Set (ℝ × ℝ)} {Λ n U V W C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hB0IN41_smooth : IsDoubleNullSolution 4 Λ D Ω r φ)
    (hint : D ⊆ closure (interior D))
    (hr : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D)
    (hn : 0 < n) (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 2 ≤ C)
    (hB0IN41_radius : U/4 ≤ r p) :
    let c2 := (2*n-1)/(2*n)
    let pu := partialU D φ p
    let r4 := ((partialV D)^[4] r) p
    let z := (Real.sqrt (r p))⁻¹
    let r1 := ((partialV D)^[1] r) p
    let r2 := ((partialV D)^[2] r) p
    let r3 := ((partialV D)^[3] r) p
    let ru := partialU D r p
    let ruv := ((partialV D)^[1] (partialU D r)) p
    let ruvv := ((partialV D)^[2] (partialU D r)) p
    let pv := ((partialV D)^[1] φ) p
    let puv := ((partialV D)^[1] (partialU D φ)) p
    let pvv := ((partialV D)^[2] φ) p
    let puvv := ((partialV D)^[2] (partialU D φ)) p
    let pvvv := ((partialV D)^[3] φ) p
    ∀ (hB0IN41_pu : |pu| ≤ C*(sourceMonomial U V W (-1,0,0)+sourceMonomial U V W (1-c2*(c2+1),0,0))),
    ∀ (hH4R4II : |r4| ≤ C*(sourceMonomial U V W (4*c2+5,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))),
    ∀ (hB0IN41_r1 : |r1| ≤ C*(sourceMonomial U V W (c2+2,0,0)+sourceMonomial U V W (0,2*n-1,0))),
    ∀ (hB0IN41_r2 : |r2| ≤ C*(sourceMonomial U V W (2*c2+3,0,0)+sourceMonomial U V W (c2+2,n-1,-1/2)+sourceMonomial U V W (0,2*n-2,0))),
    ∀ (hB0IN41_r3 : |r3| ≤ C*(sourceMonomial U V W (3*c2+4,0,0)+sourceMonomial U V W (c2+2,n-2,-1/2)+sourceMonomial U V W (0,2*n-3,0))),
    ∀ (hB0IN41_ru : |ru| ≤ C*(sourceMonomial U V W (0,0,0))),
    ∀ (hB0IN41_ruv : |ruv| ≤ C*(sourceMonomial U V W (c2+1,0,0))),
    ∀ (hB0IN41_ruvv : |ruvv| ≤ C*(sourceMonomial U V W (2*c2+2,0,0)+sourceMonomial U V W (c2+1,n-1,-1/2))),
    ∀ (hB0IN41_pv : |pv| ≤ C*(sourceMonomial U V W (-1/2,n-1,0)+sourceMonomial U V W (c2+1,0,0))),
    ∀ (hB0IN41_puv : |puv| ≤ C*(sourceMonomial U V W (-3/2,n-1,0)+sourceMonomial U V W (c2,0,0))),
    ∀ (hB0IN41_pvv : |pvv| ≤ C*(sourceMonomial U V W (-1/2,n-2,0)+sourceMonomial U V W (2*c2+2,0,0))),
    ∀ (hB0IN41_puvv : |puvv| ≤ C*(sourceMonomial U V W (-3/2,n-2,0)+sourceMonomial U V W (2*c2+1,0,0))),
    ∀ (hB0IN41_pvvv : |pvvv| ≤ C*(sourceMonomial U V W (3*c2+3,0,0)+sourceMonomial U V W (-1/2,n-3,0)+sourceMonomial U V W (c2+1,n-2,-1/2))),
    |(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p| ≤ 1000*C^12*((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  dsimp only
  intro hB0IN41_pu hH4R4II hB0IN41_r1 hB0IN41_r2 hB0IN41_r3 hB0IN41_ru hB0IN41_ruv hB0IN41_ruvv hB0IN41_pv hB0IN41_puv hB0IN41_pvv hB0IN41_puvv hB0IN41_pvvv
  let pu := partialU D φ p
  let r4 := ((partialV D)^[4] r) p
  let z := (Real.sqrt (r p))⁻¹
  let r1 := ((partialV D)^[1] r) p
  let r2 := ((partialV D)^[2] r) p
  let r3 := ((partialV D)^[3] r) p
  let ru := partialU D r p
  let ruv := ((partialV D)^[1] (partialU D r)) p
  let ruvv := ((partialV D)^[2] (partialU D r)) p
  let pv := ((partialV D)^[1] φ) p
  let puv := ((partialV D)^[1] (partialU D φ)) p
  let pvv := ((partialV D)^[2] φ) p
  let puvv := ((partialV D)^[2] (partialU D φ)) p
  let pvvv := ((partialV D)^[3] φ) p
  have hz : |z| ≤ C*sourceMonomial U V W (-1/2,0,0) := by
    simpa only [sourceMonomial,Real.rpow_zero,mul_one,z,neg_div] using h4Rii_invSqrt_bound hU hC hB0IN41_radius
  have hm := h4Rii_factor_majorant hn hU hV hW (le_trans (by norm_num : (1:ℝ)≤2) hC) hB0IN41_pu hH4R4II hz hB0IN41_r1 hB0IN41_r2 hB0IN41_r3 hB0IN41_ru hB0IN41_ruv hB0IN41_ruvv hB0IN41_pv hB0IN41_puv hB0IN41_pvv hB0IN41_puvv hB0IN41_pvvv
  have he := h4Rii_source_thirteen_products_domain hB0IN41_smooth hint hr hp
  dsimp only at he
  have heq : (partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) p = (1/2:ℝ)*pu*r4*z-(2:ℝ)*puvv*r1*r1*z*z*z-(15/16:ℝ)*pu*r1*r1*r1*r1*z*z*z*z*z*z*z-(3/4:ℝ)*pu*r2*r2*z*z*z+(3/2:ℝ)*puv*r3*z+(3/2:ℝ)*puvv*r2*z+(9/8:ℝ)*puv*r1*r1*r1*z*z*z*z*z-(13/4:ℝ)*puv*r1*r2*z*z*z-(5/4:ℝ)*pu*r1*r3*z*z*z-(1/2:ℝ)*pvv*r1*ruv*z*z*z-(1/4:ℝ)*pv*r1*ruvv*z*z*z-(1/4:ℝ)*pvvv*r1*ru*z*z*z+(9/4:ℝ)*pu*r1*r1*r2*z*z*z*z*z := by
    rw [he]
    dsimp [pu,r4,z,r1,r2,r3,ru,ruv,ruvv,pv,puv,pvv,puvv,pvvv]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [heq]
  exact hm
end

-- Integration of the source on the solution domain.
section
open Set MeasureTheory Upg277

/-- Graph node H4-RII#exponent-bookkeeping (H4MG-CLOSE L15–21,50–69):
the commuted physical source on its actual domain satisfies the separated integral
bound from the printed B0-IN41 and H4-R4II rows. The coefficient is
chosen before the outgoing cone and the curve endpoint. No monomial
majorant, measurability or integrability hypothesis is added. -/
theorem h4Rii_exponentBookkeeping_domain_of_inputs (n c0 C : ℝ)
    (hn : 4 ≤ n) (hc0 : 0 < c0) (hC : 2 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (U W V : ℝ) (D : Set (ℝ × ℝ)) (Λ : ℝ)
      (Ω r φ : ℝ × ℝ → ℝ),
      0 < V → V ≤ 1 → c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      IsDoubleNullSolution 4 Λ D Ω r φ →
      D ⊆ closure (interior D) →
      (∀ p ∈ D, 0 < r p) →
      (∀ x ∈ Icc (-U) (-W), (x,-V) ∈ D) →
      (∀ x ∈ Icc (-U) (-W), |x|/4 ≤ r (x,-V)) →
      let c2 := (2*n-1)/(2*n)
      (∀ x ∈ Icc (-U) (-W), |(partialU D φ (x,-V))| ≤ C*(sourceMonomial |x| V W (-1,0,0)+sourceMonomial |x| V W (1-c2*(c2+1),0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[4] r) (x,-V))| ≤ C*(sourceMonomial |x| V W (4*c2+5,0,0)+sourceMonomial |x| V W (c2+2,n-2,-1/2)+sourceMonomial |x| V W (0,n-3,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[1] r) (x,-V))| ≤ C*(sourceMonomial |x| V W (c2+2,0,0)+sourceMonomial |x| V W (0,2*n-1,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[2] r) (x,-V))| ≤ C*(sourceMonomial |x| V W (2*c2+3,0,0)+sourceMonomial |x| V W (c2+2,n-1,-1/2)+sourceMonomial |x| V W (0,2*n-2,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[3] r) (x,-V))| ≤ C*(sourceMonomial |x| V W (3*c2+4,0,0)+sourceMonomial |x| V W (c2+2,n-2,-1/2)+sourceMonomial |x| V W (0,2*n-3,0))) →
      (∀ x ∈ Icc (-U) (-W), |(partialU D r (x,-V))| ≤ C*(sourceMonomial |x| V W (0,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[1] (partialU D r)) (x,-V))| ≤ C*(sourceMonomial |x| V W (c2+1,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[2] (partialU D r)) (x,-V))| ≤ C*(sourceMonomial |x| V W (2*c2+2,0,0)+sourceMonomial |x| V W (c2+1,n-1,-1/2))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[1] φ) (x,-V))| ≤ C*(sourceMonomial |x| V W (-1/2,n-1,0)+sourceMonomial |x| V W (c2+1,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[1] (partialU D φ)) (x,-V))| ≤ C*(sourceMonomial |x| V W (-3/2,n-1,0)+sourceMonomial |x| V W (c2,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[2] φ) (x,-V))| ≤ C*(sourceMonomial |x| V W (-1/2,n-2,0)+sourceMonomial |x| V W (2*c2+2,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[2] (partialU D φ)) (x,-V))| ≤ C*(sourceMonomial |x| V W (-3/2,n-2,0)+sourceMonomial |x| V W (2*c2+1,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[3] φ) (x,-V))| ≤ C*(sourceMonomial |x| V W (3*c2+3,0,0)+sourceMonomial |x| V W (-1/2,n-3,0)+sourceMonomial |x| V W (c2+1,n-2,-1/2))) →
      (∫ x in (-U)..(-W), |(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) (x,-V)|) ≤
        A*(((h4RiiMonomials n).map
          (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum+V^(h4RiiBeta n)) := by
  obtain ⟨A,hA,hestimate⟩ := h4Rii_physical_integral_of_monomial_majorant n c0 (1000*C^12)
    hn hc0 (by positivity)
  refine ⟨A,hA,?_⟩
  intro U W V D Λ Ω r φ hV hV1 hcurve hWU hsol hint hr hmap hrad
  dsimp only
  intro hB0IN41_pu hH4R4II hB0IN41_r1 hB0IN41_r2 hB0IN41_r3 hB0IN41_ru hB0IN41_ruv hB0IN41_ruvv hB0IN41_pv hB0IN41_puv hB0IN41_pvv hB0IN41_puvv hB0IN41_pvvv
  have hW : 0 < W := (by positivity : 0 < c0*V^(4*n^2/(6*n-1))).trans_le hcurve
  have hn0 : 0 < n := by linarith only [hn]
  have hr4 : ContDiffOn ℝ 4 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ4 : ContDiffOn ℝ 4 φ D := hsol.2.2.2.2.1
  have hrV : ContDiffOn ℝ 3 (partialV D r) D :=
    Calc.contDiffOn_partialV hsol.2.1 hr4
  have hφU : ContDiffOn ℝ 3 (partialU D φ) D :=
    Calc.contDiffOn_partialU hsol.2.1 hφ4
  have hsqrt : ContDiffOn ℝ 3 (fun p => Real.sqrt (r p)) D :=
    (hr4.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')
  have hsource : ContDiffOn ℝ 3 (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) D :=
    (hrV.mul hφU).div (contDiffOn_const.mul hsqrt)
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hr p hp)).ne')
  have hcont : ContinuousOn (fun x => (partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) (x,-V)) (Icc (-U) (-W)) :=
    (Calc.contDiffOn_iterate_partialV hsol.2.1 3 0 hsource).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hmap
  apply hestimate U W V _ hV hV1 hcurve hWU hcont
  intro x hx
  have hx0 : x < 0 := hx.2.trans_lt (neg_neg_of_pos hW)
  have hh := h4Rii_sourceMajorant_domain_of_inputs hsol hint hr (hmap x hx) hn0
    (abs_pos.mpr hx0.ne) hV hW hC (hrad x hx)
  dsimp only at hh
  have hb := hh (hB0IN41_pu x hx) (hH4R4II x hx) (hB0IN41_r1 x hx) (hB0IN41_r2 x hx) (hB0IN41_r3 x hx) (hB0IN41_ru x hx) (hB0IN41_ruv x hx) (hB0IN41_ruvv x hx) (hB0IN41_pv x hx) (hB0IN41_puv x hx) (hB0IN41_pvv x hx) (hB0IN41_puvv x hx) (hB0IN41_pvvv x hx)
  have hsum : ((h4RiiMonomials n).map (sourceMonomial |x| V W)).sum =
      ((h4RiiMonomials n).map (fun m => V^m.2.1*W^m.2.2*|x|^m.1)).sum := by
    congr 1
    apply List.map_congr_left
    intro m _
    dsimp [sourceMonomial]
    ring
  rw [hsum] at hb
  exact hb
end

end CriticalCollapse.C3Fwd
