module

public import CriticalCollapse.Proofs.RrChainA.OverlapPowers

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.1, source L.1242): on
Region I the background power relation converts the curve lower bound
to exactly the monomial needed for the radius jets. -/
theorem strip2Dt_overlapRadiusPower {T W K a m : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 < W) (hK : 0 < K)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hindex : 2*m*a = 2*m-1)
    (hcurve : K*T^(a+2) ≤ W^(2*m)) :
    T^(a+2) ≤ K^(-a)*W^(2*m-1) := by
  have H := RrChainA.rr651_overlapPower hT hT1
    (Real.rpow_nonneg hW.le (2*m)) hK ha ha1 hcurve
  rw [← Real.rpow_mul hW.le,hindex] at H
  exact H

/-- Graph node STRIP2-DT (source L.1148, L.1196, L.1242): the
Region I second/third radius estimates give the strip data weights
under the actual power chart. One coefficient is chosen before T,W
and the pointwise radius jets. This is a numerical implication; actual
source estimates are supplied separately by the landed Region I results. -/
theorem strip2Dt_overlapRadiusBounds {A K a m : ℝ}
    (hA : 0 < A) (hK : 0 < K) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hm : 4 ≤ m) (hindex : 2*m*a = 2*m-1) :
    ∃ C > 0, ∀ T W r1 r2 r3 : ℝ,
      0 < T → T ≤ 1 → 0 < W →
      K*T^(a+2) ≤ W^(2*m) →
      |r1| ≤ A →
      |r2| ≤ A*T^(a+2)*W^(-2*m*(a+1)) →
      |r3| ≤ A*T^(a+2)*W^(-2*m*(a+2)) →
      |(2*m*W^(2*m-1))*r1| ≤ C*W^(2*m-1) ∧
      |(2*m*W^(2*m-1))^2*r2-
        (2*m*(2*m-1)*W^(2*m-2))*r1| ≤ C*W^(2*m-2) ∧
      |(2*m*W^(2*m-1))^3*r3-
        3*(2*m*W^(2*m-1))*(2*m*(2*m-1)*W^(2*m-2))*r2+
        (2*m*(2*m-1)*(2*m-2)*W^(2*m-3))*r1| ≤ C*W^(2*m-3) := by
  let d := 2*m
  let F := K^(-a)
  let C1 := A*d
  let C2 := A*(d^2*F+d*(d-1))
  let C3 := A*((d^3+3*d^2*(d-1))*F+d*(d-1)*(d-2))
  have hd : 0 < d := by dsimp [d]; linarith only [hm]
  have hd1 : 0 ≤ d-1 := by dsimp [d]; linarith only [hm]
  have hd2 : 0 ≤ d-2 := by dsimp [d]; linarith only [hm]
  have hF : 0 < F := Real.rpow_pos_of_pos hK _
  have hC1 : 0 < C1 := mul_pos hA hd
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
  refine ⟨C1+C2+C3,by linarith only [hC1,hC2,hC3],?_⟩
  intro T W r1 r2 r3 hT hT1 hW hcurve hr1 hr2 hr3
  have hr2' : |r2| ≤ A*T^(a+2)*W^(-d*(a+1)) := by
    simpa only [d,neg_mul] using hr2
  have hr3' : |r3| ≤ A*T^(a+2)*W^(-d*(a+2)) := by
    simpa only [d,neg_mul] using hr3
  have hTF := strip2Dt_overlapRadiusPower hT hT1 hW hK ha ha1 hindex hcurve
  change T^(a+2) ≤ F*W^(d-1) at hTF
  have prod (e : ℝ) : T^(a+2)*W^e ≤ F*W^(d-1+e) := by
    calc
      _ ≤ (F*W^(d-1))*W^e := mul_le_mul_of_nonneg_right hTF (by positivity)
      _ = _ := by rw [Real.rpow_add hW]; ring
  have e2 : (W^(d-1))^2*W^(-d*(a+1)) = W^(-1 : ℝ) := by
    rw [← Real.rpow_mul_natCast hW.le,← Real.rpow_add hW]
    congr 1
    norm_num only [Nat.cast_ofNat]
    dsimp only [d]
    nlinarith only [hindex]
  have e31 : (W^(d-1))^3*W^(-d*(a+2)) = W^(-2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hW.le,← Real.rpow_add hW]
    congr 1
    norm_num only [Nat.cast_ofNat]
    dsimp only [d]
    nlinarith only [hindex]
  have e32 : W^(d-1)*W^(d-2)*W^(-d*(a+1)) = W^(-2 : ℝ) := by
    rw [← Real.rpow_add hW,← Real.rpow_add hW]
    congr 1
    dsimp only [d]
    nlinarith only [hindex]
  have p2 : |(d*W^(d-1))^2*r2| ≤ A*d^2*F*W^(d-2) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (d*W^(d-1))^2*(A*T^(a+2)*W^(-d*(a+1))) :=
        mul_le_mul_of_nonneg_left hr2' (by positivity)
      _ = A*d^2*(T^(a+2)*W^(-1 : ℝ)) := by rw [mul_pow]; rw [← e2]; ring
      _ ≤ A*d^2*(F*W^(d-2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [show d-1+(-1 : ℝ) = d-2 by ring] using prod (-1)
      _ = _ := by ring
  have p31 : |(d*W^(d-1))^3*r3| ≤ A*d^3*F*W^(d-3) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d*W^(d-1))^3)]
    calc
      _ ≤ (d*W^(d-1))^3*(A*T^(a+2)*W^(-d*(a+2))) :=
        mul_le_mul_of_nonneg_left hr3' (by positivity)
      _ = A*d^3*(T^(a+2)*W^(-2 : ℝ)) := by rw [mul_pow]; rw [← e31]; ring
      _ ≤ A*d^3*(F*W^(d-3)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [show d-1+(-2 : ℝ) = d-3 by ring] using prod (-2)
      _ = _ := by ring
  have p32 : |3*(d*W^(d-1))*(d*(d-1)*W^(d-2))*r2| ≤
      3*A*d^2*(d-1)*F*W^(d-3) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*(d*W^(d-1))*(d*(d-1)*W^(d-2)))]
    calc
      _ ≤ (3*(d*W^(d-1))*(d*(d-1)*W^(d-2)))*(A*T^(a+2)*W^(-d*(a+1))) :=
        mul_le_mul_of_nonneg_left hr2' (by positivity)
      _ = 3*A*d^2*(d-1)*(T^(a+2)*W^(-2 : ℝ)) := by rw [← e32]; ring
      _ ≤ 3*A*d^2*(d-1)*(F*W^(d-3)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [show d-1+(-2 : ℝ) = d-3 by ring] using prod (-2)
      _ = _ := by ring
  have last {k : ℝ} (hk : 0 ≤ k) (e : ℝ) : |k*W^e*r1| ≤ k*A*W^e := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ k*W^e)]
    calc
      _ ≤ k*W^e*A := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ = _ := by ring
  have b1 : |d*W^(d-1)*r1| ≤ C1*W^(d-1) := by
    simpa only [C1,mul_comm d A] using last hd.le (d-1)
  have b2 : |(d*W^(d-1))^2*r2-(d*(d-1)*W^(d-2))*r1| ≤ C2*W^(d-2) := by
    calc
      _ ≤ |(d*W^(d-1))^2*r2|+|(d*(d-1)*W^(d-2))*r1| := abs_sub _ _
      _ ≤ A*d^2*F*W^(d-2)+(d*(d-1))*A*W^(d-2) :=
        add_le_add p2 (last (by positivity) (d-2))
      _ = _ := by dsimp [C2]; ring
  have b3 : |(d*W^(d-1))^3*r3-3*(d*W^(d-1))*(d*(d-1)*W^(d-2))*r2+
      (d*(d-1)*(d-2)*W^(d-3))*r1| ≤ C3*W^(d-3) := by
    calc
      _ ≤ |(d*W^(d-1))^3*r3|+|3*(d*W^(d-1))*(d*(d-1)*W^(d-2))*r2|+
          |(d*(d-1)*(d-2)*W^(d-3))*r1| := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ A*d^3*F*W^(d-3)+3*A*d^2*(d-1)*F*W^(d-3)+
          (d*(d-1)*(d-2))*A*W^(d-3) :=
        add_le_add (add_le_add p31 p32) (last (by positivity) (d-3))
      _ = _ := by dsimp [C3]; ring
  have lift {x c e : ℝ} (hx : x ≤ c*W^e) (hc : c ≤ C1+C2+C3) :
      x ≤ (C1+C2+C3)*W^e := hx.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  exact ⟨lift b1 (by linarith only [hC2,hC3]),
    lift b2 (by linarith only [hC1,hC3]),lift b3 (by linarith only [hC1,hC2])⟩

end CriticalCollapse.RrChainC
