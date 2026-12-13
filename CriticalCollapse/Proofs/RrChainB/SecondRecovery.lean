module

public import CriticalCollapse.Proofs.RrChainB.WeightedSecond

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- Graph node RR-63-DC2, D2v (RR-63D-C2 §3.6): recover the second
scalar jet from the integrated weighted second jet. Both cubic and
second C0 bounds are used, exactly as in the source. The weights Z<=Y
and Z*Q<=Y express theta<=1/2; all constants are fixed before the point.
These are analytic inputs, not abbreviated predecessor hypotheses. -/
theorem rr63Dc2_secondJetFromWeighted
    {r R f fv fvv rv rvv W E Z Y V Q C0 C1 CW CR : ℝ}
    (hr : 0 < r) (hcomp : r/3 ≤ R) (hV : 0 < V)
    (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hY : 0 ≤ Y) (_hQ : 0 ≤ Q)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCW : 0 ≤ CW) (hCR : 0 ≤ CR)
    (hZY : Z ≤ Y) (hZQ : Z*Q ≤ Y)
    (hrv : |rv| ≤ 1) (hrvv : |rvv| ≤ CR/V*Q)
    (hf : |f| ≤ C0*E*r^3*Z) (hf2 : |f| ≤ C0*E*r^2*Z*V)
    (hfv : |fv| ≤ C1*E*r^2*Z)
    (hW : W = Real.sqrt R*fvv+rv*fv/Real.sqrt R+
      f*rvv/(2*Real.sqrt R)-f*rv^2/(4*(Real.sqrt R)^3))
    (hWb : |W| ≤ CW*E*r*Real.sqrt r*Y) :
    |fvv| ≤ (2*CW+3*C1+3*C0+2*C0*CR)*E*r*Y := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hcomp
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsq := Real.sq_sqrt hR.le
  have hsqr := Real.sq_sqrt hr.le
  have hcmp : r ≤ 3*R := by linarith only [hcomp]
  have hscomp : Real.sqrt r ≤ 2*Real.sqrt R := by
    nlinarith only [hcmp,hsq,hsqr,Real.sqrt_nonneg r,hs]
  have hrel : R*fvv = Real.sqrt R*W-rv*fv-f*rvv/2+f*rv^2/(4*R) := by
    have H : (Real.sqrt R)^2*fvv = Real.sqrt R*W-rv*fv-f*rvv/2+
        f*rv^2/(4*(Real.sqrt R)^2) := by
      rw [hW]
      field_simp
      ring
    simpa only [hsq] using H
  have tW : |Real.sqrt R*W| ≤ 2*CW*E*r*R*Y := by
    rw [abs_mul,abs_of_pos hs]
    calc
      _ ≤ Real.sqrt R*(CW*E*r*Real.sqrt r*Y) :=
        mul_le_mul_of_nonneg_left hWb hs.le
      _ ≤ Real.sqrt R*(CW*E*r*(2*Real.sqrt R)*Y) := by gcongr
      _ = 2*CW*E*r*(Real.sqrt R)^2*Y := by ring
      _ = _ := by rw [hsq]
  have tv : |rv*fv| ≤ 3*C1*E*r*R*Y := by
    rw [abs_mul]
    calc
      _ ≤ 1*(C1*E*r^2*Z) := mul_le_mul hrv hfv (abs_nonneg fv) (by norm_num)
      _ = C1*E*r^2*Z := one_mul _
      _ ≤ C1*E*r^2*Y := mul_le_mul_of_nonneg_left hZY (by positivity)
      _ = C1*E*r*r*Y := by ring
      _ ≤ C1*E*r*(3*R)*Y := by gcongr
      _ = _ := by ring
  have tmix : |f*rvv/2| ≤ 2*C0*CR*E*r*R*Y := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (C0*E*r^2*Z*V)*(CR/V*Q)/2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul hf2 hrvv (abs_nonneg rvv) (by positivity)) (by norm_num)
      _ = (C0*CR*E*r^2/2)*(Z*Q) := by field_simp
      _ ≤ (C0*CR*E*r^2/2)*Y := mul_le_mul_of_nonneg_left hZQ (by positivity)
      _ = (C0*CR*E*r/2)*r*Y := by ring
      _ ≤ (C0*CR*E*r/2)*(3*R)*Y := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ C0*CR*E*r*R*Y by positivity]
  have tcube : |f*rv^2/(4*R)| ≤ 3*C0*E*r*R*Y := by
    rw [abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 4*R)]
    apply (div_le_iff₀ (by positivity : 0 < 4*R)).2
    have hr2 : r^2 ≤ 9*R^2 := by nlinarith only [hcmp,hr,hR]
    have hm := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ C0*E*r*Y by positivity)
    have H : |f| *|rv|^2 ≤ C0*E*r^3*Y := by
      calc
        _ ≤ (C0*E*r^3*Z)*1 := mul_le_mul hf
          (by nlinarith only [hrv,abs_nonneg rv]) (by positivity) (by positivity)
        _ = C0*E*r^3*Z := mul_one _
        _ ≤ _ := mul_le_mul_of_nonneg_left hZY (by positivity)
    nlinarith only [H,hm,show 0 ≤ C0*E*r*R^2*Y by positivity]
  have H0 := abs_add_le (Real.sqrt R*W-rv*fv-f*rvv/2) (f*rv^2/(4*R))
  have H1 := abs_sub (Real.sqrt R*W-rv*fv) (f*rvv/2)
  have H2 := abs_sub (Real.sqrt R*W) (rv*fv)
  rw [← hrel,abs_mul,abs_of_pos hR] at H0
  have H : R*|fvv| ≤ R*((2*CW+3*C1+3*C0+2*C0*CR)*E*r*Y) := by
    linarith only [H0,H1,H2,tW,tv,tmix,tcube]
  exact (mul_le_mul_iff_right₀ hR).mp H

end CriticalCollapse.RrChainB
