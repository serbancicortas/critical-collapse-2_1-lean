module

public import CriticalCollapse.Proofs.H4Glue.RadiusProductsA
public import CriticalCollapse.Proofs.H4Glue.RadiusProductsB
public import CriticalCollapse.Proofs.H4Glue.DomainRadiusIdentity

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set B0.Hyp51

private theorem radiusFactor_0 {U V W K n c C l3 r1 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : 1 ≤ C)
    (hl3 : |l3| ≤ C*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0))))
    (hr1 : |r1| ≤ C*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))))
    : |1*l3*r1| ≤ 6*C^4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hFl3 : 0 ≤ (sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0))) := by unfold sourceMonomial; positivity
  have hFr1 : 0 ≤ (sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))) := by unfold sourceMonomial; positivity
  have hb : |1*l3*r1| ≤ 1*C^2*((sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0)))*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))) := by
    calc |1*l3*r1| = 1*|l3| * |r1| := by simp only [abs_mul]; norm_num
      _ ≤ 1*(C*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0))))*(C*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))) := by gcongr
      _ = _ := by ring
  have hp := h4R4II_product_0 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  calc |1*l3*r1| ≤ 1*C^2*((sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0)))*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))) := hb
       _ ≤ 1*C^4*((sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0)))*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))) := by gcongr; norm_num
       _ ≤ 1*C^4*(6*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

private theorem radiusFactor_1 {U V W K n c C l2 r2 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : 1 ≤ C)
    (hl2 : |l2| ≤ C*(sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))))
    (hr2 : |r2| ≤ C*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))))
    : |2*l2*r2| ≤ 12*C^4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hFl2 : 0 ≤ (sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))) := by unfold sourceMonomial; positivity
  have hFr2 : 0 ≤ (sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))) := by unfold sourceMonomial; positivity
  have hb : |2*l2*r2| ≤ 2*C^2*((sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2)))*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))) := by
    calc |2*l2*r2| = 2*|l2| * |r2| := by simp only [abs_mul]; norm_num
      _ ≤ 2*(C*(sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))))*(C*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))) := by gcongr
      _ = _ := by ring
  have hp := h4R4II_product_1 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  calc |2*l2*r2| ≤ 2*C^2*((sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2)))*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))) := hb
       _ ≤ 2*C^4*((sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2)))*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))) := by gcongr; norm_num
       _ ≤ 2*C^4*(6*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

private theorem radiusFactor_2 {U V W K n c C l1 r3 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : 1 ≤ C)
    (hl1 : |l1| ≤ C*(sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2))))
    (hr3 : |r3| ≤ C*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0))))
    : |1*l1*r3| ≤ 6*C^4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hFl1 : 0 ≤ (sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2))) := by unfold sourceMonomial; positivity
  have hFr3 : 0 ≤ (sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0))) := by unfold sourceMonomial; positivity
  have hb : |1*l1*r3| ≤ 1*C^2*((sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2)))*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0)))) := by
    calc |1*l1*r3| = 1*|l1| * |r3| := by simp only [abs_mul]; norm_num
      _ ≤ 1*(C*(sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2))))*(C*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0)))) := by gcongr
      _ = _ := by ring
  have hp := h4R4II_product_2 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  calc |1*l1*r3| ≤ 1*C^2*((sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2)))*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0)))) := hb
       _ ≤ 1*C^4*((sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2)))*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0)))) := by gcongr; norm_num
       _ ≤ 1*C^4*(6*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

private theorem radiusFactor_3 {U V W K n c C r2 p1 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : 1 ≤ C)
    (hr2 : |r2| ≤ C*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))))
    (hp1 : |p1| ≤ C*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))))
    : |1*r2*p1*p1| ≤ 12*C^4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hFr2 : 0 ≤ (sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))) := by unfold sourceMonomial; positivity
  have hFp1 : 0 ≤ (sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))) := by unfold sourceMonomial; positivity
  have hb : |1*r2*p1*p1| ≤ 1*C^3*((sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))) := by
    calc |1*r2*p1*p1| = 1*|r2| * |p1| * |p1| := by simp only [abs_mul]; norm_num
      _ ≤ 1*(C*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))))*(C*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))))*(C*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))) := by gcongr
      _ = _ := by ring
  have hp := h4R4II_product_3 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  calc |1*r2*p1*p1| ≤ 1*C^3*((sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))) := hb
       _ ≤ 1*C^4*((sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))) := by gcongr; norm_num
       _ ≤ 1*C^4*(12*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

private theorem radiusFactor_4 {U V W K n c C r1 p1 p2 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))))
    (hp1 : |p1| ≤ C*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))))
    (hp2 : |p2| ≤ C*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))))
    : |4*r1*p1*p2| ≤ 32*C^4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hFr1 : 0 ≤ (sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))) := by unfold sourceMonomial; positivity
  have hFp1 : 0 ≤ (sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))) := by unfold sourceMonomial; positivity
  have hFp2 : 0 ≤ (sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))) := by unfold sourceMonomial; positivity
  have hb : |4*r1*p1*p2| ≤ 4*C^3*((sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))) := by
    calc |4*r1*p1*p2| = 4*|r1| * |p1| * |p2| := by simp only [abs_mul]; norm_num
      _ ≤ 4*(C*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))))*(C*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))))*(C*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))) := by gcongr
      _ = _ := by ring
  have hp := h4R4II_product_4 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  calc |4*r1*p1*p2| ≤ 4*C^3*((sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))) := hb
       _ ≤ 4*C^4*((sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))) := by gcongr; norm_num
       _ ≤ 4*C^4*(8*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

private theorem radiusFactor_5 {U V W K n c C r p2 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : 1 ≤ C)
    (hr : |r| ≤ C*(sourceMonomial U V W ((1),(0),(0))))
    (hp2 : |p2| ≤ C*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))))
    : |2*r*p2*p2| ≤ 8*C^4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hFr : 0 ≤ (sourceMonomial U V W ((1),(0),(0))) := by unfold sourceMonomial; positivity
  have hFp2 : 0 ≤ (sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))) := by unfold sourceMonomial; positivity
  have hb : |2*r*p2*p2| ≤ 2*C^3*((sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))) := by
    calc |2*r*p2*p2| = 2*|r| * |p2| * |p2| := by simp only [abs_mul]; norm_num
      _ ≤ 2*(C*(sourceMonomial U V W ((1),(0),(0))))*(C*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))))*(C*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))) := by gcongr
      _ = _ := by ring
  have hp := h4R4II_product_5 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  calc |2*r*p2*p2| ≤ 2*C^3*((sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))) := hb
       _ ≤ 2*C^4*((sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0)))) := by gcongr; norm_num
       _ ≤ 2*C^4*(4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

private theorem radiusFactor_6 {U V W K n c C r p1 p3 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hn : 4 ≤ n) (hc : 0 ≤ c)
    (hC : 1 ≤ C)
    (hr : |r| ≤ C*(sourceMonomial U V W ((1),(0),(0))))
    (hp1 : |p1| ≤ C*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))))
    (hp3 : |p3| ≤ C*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2))))
    : |2*r*p1*p3| ≤ 12*C^4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hFr : 0 ≤ (sourceMonomial U V W ((1),(0),(0))) := by unfold sourceMonomial; positivity
  have hFp1 : 0 ≤ (sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))) := by unfold sourceMonomial; positivity
  have hFp3 : 0 ≤ (sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2))) := by unfold sourceMonomial; positivity
  have hb : |2*r*p1*p3| ≤ 2*C^3*((sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2)))) := by
    calc |2*r*p1*p3| = 2*|r| * |p1| * |p3| := by simp only [abs_mul]; norm_num
      _ ≤ 2*(C*(sourceMonomial U V W ((1),(0),(0))))*(C*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))))*(C*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2)))) := by gcongr
      _ = _ := by ring
  have hp := h4R4II_product_6 hU hV hW hU1 hV1 hWU hK hcurve hn hc
  calc |2*r*p1*p3| ≤ 2*C^3*((sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2)))) := hb
       _ ≤ 2*C^4*((sourceMonomial U V W ((1),(0),(0)))*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0)))*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2)))) := by gcongr; norm_num
       _ ≤ 2*C^4*(6*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0))) := mul_le_mul_of_nonneg_left hp (by positivity)
       _ = _ := by ring

/-- Graph node H4-R4II (H4-CHECK L104–106, L285; arXiv v1 L.1875):
the printed three-weight fourth-radius estimate follows from the
seven-product Raychaudhuri identity and the Region II predecessor rows.
The constant 1000 C^4 K^4 precedes U,V,W and the evaluation point.
The equation and log-lapse regularity follow internally from the solution;
only the quantitative section 4.3.3 rows remain as predecessor inputs. -/
theorem h4R4II_domain_of_inputs {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) {n c U V W C K : ℝ}
    (hn : 4 ≤ n) (hc : c = (2*n-1)/(2*n))
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W)
    (hU1 : U ≤ 1) (hV1 : V ≤ 1) (hWU : W ≤ U)
    (hK : 1 ≤ K) (hcurve : V^n ≤ K*W) (hC : 1 ≤ C)
    (hB0IN41_r : |r p| ≤ C*(sourceMonomial U V W ((1),(0),(0))))
    (hB0IN41_r1 : |((partialV D)^[1] r) p| ≤ C*(sourceMonomial U V W ((c + 2),(0),(0))+sourceMonomial U V W ((0),(2*n - 1),(0))))
    (hB0IN41_r2 : |((partialV D)^[2] r) p| ≤ C*(sourceMonomial U V W ((2*c + 3),(0),(0))+sourceMonomial U V W ((c + 2),(n - 1),(-1/2))+sourceMonomial U V W ((0),(2*n - 2),(0))))
    (hB0IN41_r3 : |((partialV D)^[3] r) p| ≤ C*(sourceMonomial U V W ((3*c + 4),(0),(0))+sourceMonomial U V W ((c + 2),(n - 2),(-1/2))+sourceMonomial U V W ((0),(2*n - 3),(0))))
    (hB0IN41_p1 : |((partialV D)^[1] φ) p| ≤ C*(sourceMonomial U V W ((-1/2),(n - 1),(0))+sourceMonomial U V W ((c + 1),(0),(0))))
    (hB0IN41_p2 : |((partialV D)^[2] φ) p| ≤ C*(sourceMonomial U V W ((-1/2),(n - 2),(0))+sourceMonomial U V W ((2*c + 2),(0),(0))))
    (hB0IN41_p3 : |((partialV D)^[3] φ) p| ≤ C*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((-1/2),(n - 3),(0))+sourceMonomial U V W ((c + 1),(n - 2),(-1/2))))
    (hB0IN41_l1 : |((partialV D)^[1] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial U V W ((c + 1),(0),(0))+sourceMonomial U V W ((0),(n - 1),(-1/2))))
    (hB0IN41_l2 : |((partialV D)^[2] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial U V W ((2*c + 2),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))))
    (hB0IN41_l3 : |((partialV D)^[3] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial U V W ((3*c + 3),(0),(0))+sourceMonomial U V W ((0),(n - 2),(-1/2))+sourceMonomial U V W ((-1/2),(n - 3),(0))))
    : |((partialV D)^[4] r) p| ≤ 1000*C^4*K^4*(sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by
  have hc0 : 0 ≤ c := by rw [hc]; apply div_nonneg <;> linarith only [hn]
  have hb0 := radiusFactor_0 hU hV hW hU1 hV1 hWU hK hcurve hn hc0 hC hB0IN41_l3 hB0IN41_r1
  have hb1 := radiusFactor_1 hU hV hW hU1 hV1 hWU hK hcurve hn hc0 hC hB0IN41_l2 hB0IN41_r2
  have hb2 := radiusFactor_2 hU hV hW hU1 hV1 hWU hK hcurve hn hc0 hC hB0IN41_l1 hB0IN41_r3
  have hb3 := radiusFactor_3 hU hV hW hU1 hV1 hWU hK hcurve hn hc0 hC hB0IN41_r2 hB0IN41_p1
  have hb4 := radiusFactor_4 hU hV hW hU1 hV1 hWU hK hcurve hn hc0 hC hB0IN41_r1 hB0IN41_p1 hB0IN41_p2
  have hb5 := radiusFactor_5 hU hV hW hU1 hV1 hWU hK hcurve hn hc0 hC hB0IN41_r hB0IN41_p2
  have hb6 := radiusFactor_6 hU hV hW hU1 hV1 hWU hK hcurve hn hc0 hC hB0IN41_r hB0IN41_p1 hB0IN41_p3
  have he := h4R4II_identity_domain hsol hp
  dsimp only at he
  rw [he]
  have heq : ((partialV D)^[3] (fun q => Real.log (Ω q))) p*((partialV D)^[1] r) p+2*((partialV D)^[2] (fun q => Real.log (Ω q))) p*((partialV D)^[2] r) p+((partialV D)^[1] (fun q => Real.log (Ω q))) p*((partialV D)^[3] r) p-
      (((partialV D)^[2] r) p*(((partialV D)^[1] φ) p)^2+4*((partialV D)^[1] r) p*((partialV D)^[1] φ) p*((partialV D)^[2] φ) p+
      2*r p*(((partialV D)^[2] φ) p)^2+2*r p*((partialV D)^[1] φ) p*((partialV D)^[3] φ) p) = 1*((partialV D)^[3] (fun q => Real.log (Ω q))) p*((partialV D)^[1] r) p+2*((partialV D)^[2] (fun q => Real.log (Ω q))) p*((partialV D)^[2] r) p+1*((partialV D)^[1] (fun q => Real.log (Ω q))) p*((partialV D)^[3] r) p-1*((partialV D)^[2] r) p*((partialV D)^[1] φ) p*((partialV D)^[1] φ) p-4*((partialV D)^[1] r) p*((partialV D)^[1] φ) p*((partialV D)^[2] φ) p-2*r p*((partialV D)^[2] φ) p*((partialV D)^[2] φ) p-2*r p*((partialV D)^[1] φ) p*((partialV D)^[3] φ) p := by ring
  simp only [Function.iterate_one] at heq
  rw [heq]
  let t0 : ℝ := 1*((partialV D)^[3] (fun q => Real.log (Ω q))) p*((partialV D)^[1] r) p
  let t1 : ℝ := 2*((partialV D)^[2] (fun q => Real.log (Ω q))) p*((partialV D)^[2] r) p
  let t2 : ℝ := 1*((partialV D)^[1] (fun q => Real.log (Ω q))) p*((partialV D)^[3] r) p
  let t3 : ℝ := 1*((partialV D)^[2] r) p*((partialV D)^[1] φ) p*((partialV D)^[1] φ) p
  let t4 : ℝ := 4*((partialV D)^[1] r) p*((partialV D)^[1] φ) p*((partialV D)^[2] φ) p
  let t5 : ℝ := 2*r p*((partialV D)^[2] φ) p*((partialV D)^[2] φ) p
  let t6 : ℝ := 2*r p*((partialV D)^[1] φ) p*((partialV D)^[3] φ) p
  have ht0 : |t0| ≤ |t0| := le_rfl
  have ht1 : |t0+t1| ≤ |t0|+|t1| :=
    (abs_add_le (t0) t1).trans (add_le_add ht0 le_rfl)
  have ht2 : |t0+t1+t2| ≤ |t0|+|t1|+|t2| :=
    (abs_add_le (t0+t1) t2).trans (add_le_add ht1 le_rfl)
  have ht3 : |t0+t1+t2-t3| ≤ |t0|+|t1|+|t2|+|t3| :=
    (abs_sub (t0+t1+t2) t3).trans (add_le_add ht2 le_rfl)
  have ht4 : |t0+t1+t2-t3-t4| ≤ |t0|+|t1|+|t2|+|t3|+|t4| :=
    (abs_sub (t0+t1+t2-t3) t4).trans (add_le_add ht3 le_rfl)
  have ht5 : |t0+t1+t2-t3-t4-t5| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5| :=
    (abs_sub (t0+t1+t2-t3-t4) t5).trans (add_le_add ht4 le_rfl)
  have ht6 : |t0+t1+t2-t3-t4-t5-t6| ≤ |t0|+|t1|+|t2|+|t3|+|t4|+|t5|+|t6| :=
    (abs_sub (t0+t1+t2-t3-t4-t5) t6).trans (add_le_add ht5 le_rfl)
  have hS : 0 ≤ (sourceMonomial U V W (4*c+5,0,0)+sourceMonomial U V W (c+2,n-2,-1/2)+sourceMonomial U V W (0,n-3,0)) := by unfold sourceMonomial; positivity
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  dsimp [t0,t1,t2,t3,t4,t5,t6] at ht6
  simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq] at ht6 hb0 hb1 hb2 hb3 hb4 hb5 hb6 ⊢
  linarith only [ht6,hb0,hb1,hb2,hb3,hb4,hb5,hb6,mul_nonneg (mul_nonneg (pow_nonneg hC0 4) (sq_nonneg (K^2))) hS]

end CriticalCollapse.H4Glue
