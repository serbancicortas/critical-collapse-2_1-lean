module

public import CriticalCollapse.Proofs.MiscBGA.ThetaIntegral

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set MeasureTheory

private theorem theta_rpow_square {v : ℝ} (hv : 0 < v) (a b : ℝ) :
    (v^a)^2 * v^b = v^(2*a+b) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, ← Real.rpow_add hv]
  congr 1
  ring

/-- Graph node BTHETA: multiply
the full source BTheta-prime bound by the actual weight bound and the
Duhamel square-root factor. The four resulting monomials are integrable
from every positive comparison-curve endpoint. -/
theorem btheta_sourceMajorant {U V s d n k C W Theta : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hs : 0 < s) (hsU : s ≤ U)
    (hd : 0 ≤ d + 2) (hk : 0 < k) (hC : 0 ≤ C)
    (hW : W ≤ C * ((s^(d+2)+V^(2*n-1))*s^(d+2) /
      ((U^(d+2)+V^(2*n-1))^2*s)))
    (hTheta : |Theta| ≤ C *
      (s^(-2:ℝ) + s^(-(1/2):ℝ)*V^(-3*n)*min 1 ((V^(2*n-1)/s^(d+2))^2) +
        if V^(2*n-1) < s^(d+2) then
          (s^(d+2))⁻¹^2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)*
            (s^(d+1)+s^(-(1/2):ℝ)*V^(n-1)) else 0)) :
    (s/U)^(1/2:ℝ) * W * |Theta| ≤ C^2 *
      (s^(d-1/2)/(U^(1/2:ℝ)*U^(d+2)) +
        2*V^(n-2)/(U^(1/2:ℝ)*(U^(d+2))^2)*s⁻¹ +
        2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)/
          (U^(1/2:ℝ)*(U^(d+2))^2)*s^(d+1/2) +
        2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(2*n-2)/
          (U^(1/2:ℝ)*(U^(d+2))^2)*s⁻¹) := by
  let X := U^(d+2)
  let x := s^(d+2)
  let Y := V^(2*n-1)
  let R := (k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)*
    (s^(d+1)+s^(-(1/2):ℝ)*V^(n-1))
  let w := (x+Y)*x/((X+Y)^2*s)
  have hX : 0 < X := by dsimp [X]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hxX : x ≤ X := Real.rpow_le_rpow hs.le hsU hd
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have he := btheta_weightEnvelope hX hx hY hs hxX
    (by positivity : 0 ≤ s^(-2:ℝ))
    (by positivity : 0 ≤ s^(-(1/2):ℝ)*V^(-3*n)) hR
  let E := s^(-2:ℝ)+s^(-(1/2):ℝ)*V^(-3*n)*min 1 ((Y/x)^2)+
    if Y<x then x⁻¹^2*R else 0
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hE : 0 ≤ E := by
    dsimp [E]
    split_ifs <;> positivity
  have hTh : |Theta| ≤ C * E := by
    simpa only [E,R,x,Y,mul_assoc] using hTheta
  have hWe : W*|Theta| ≤ C^2*(w*E) := by
    calc
      _ ≤ (C*w)*|Theta| := mul_le_mul_of_nonneg_right hW (abs_nonneg _)
      _ ≤ (C*w)*(C*E) := mul_le_mul_of_nonneg_left hTh (by positivity)
      _ = C^2*(w*E) := by ring
  have hbase := mul_le_mul_of_nonneg_left hWe (show 0 ≤ (s/U)^(1/2:ℝ) by positivity)
  have henv := mul_le_mul_of_nonneg_left he (show 0 ≤ (s/U)^(1/2:ℝ)*C^2 by positivity)
  have heA : (s/U)^(1/2:ℝ)*(x/(X*s)*s^(-2:ℝ)) =
      s^(d-1/2)/(U^(1/2:ℝ)*X) := by
    rw [Real.div_rpow hs.le hU.le,
      show d-1/2=(d+2)+(-2)+(1/2)-(1:ℝ) by ring,
      Real.rpow_sub hs, Real.rpow_add hs, Real.rpow_add hs, Real.rpow_one]
    dsimp [x]
    ring
  have heB : (s/U)^(1/2:ℝ)*(2*Y^2/(X^2*s)*(s^(-(1/2):ℝ)*V^(-3*n))) =
      2*V^(n-2)/(U^(1/2:ℝ)*X^2)*s⁻¹ := by
    rw [Real.div_rpow hs.le hU.le]
    have hss : s^(1/2:ℝ)*s^(-(1/2):ℝ)=1 := by
      rw [← Real.rpow_add hs]; norm_num
    have hvv : Y^2*V^(-3*n)=V^(n-2) := by
      dsimp [Y]
      rw [theta_rpow_square hV]
      congr 1
      ring
    calc
      _ = (2/(U^(1/2:ℝ)*X^2)*s⁻¹)*(Y^2*V^(-3*n))*
        (s^(1/2:ℝ)*s^(-(1/2):ℝ)) := by ring
      _ = _ := by rw [hss,hvv]; ring
  have heC : (s/U)^(1/2:ℝ)*(2/(X^2*s)*R) =
      2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)/(U^(1/2:ℝ)*X^2)*s^(d+1/2)+
      2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(2*n-2)/(U^(1/2:ℝ)*X^2)*s⁻¹ := by
    rw [Real.div_rpow hs.le hU.le]
    have hss : s^(1/2:ℝ)*s^(-(1/2):ℝ)=1 := by
      rw [← Real.rpow_add hs]; norm_num
    have hsD : s^(d+1/2) = s^(1/2:ℝ)*s^(d+1)/s := by
      rw [← Real.rpow_add hs,
        show d+1/2=(1/2)+(d+1)-(1:ℝ) by ring, Real.rpow_sub hs, Real.rpow_one]
    have hvv : V^(2*n-2)=(V^(n-1))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV.le]
      congr 1
      ring
    dsimp only [R]
    rw [hsD,hvv]
    calc
      _ = 2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)/
          (U^(1/2:ℝ)*X^2)*(s^(1/2:ℝ)*s^(d+1)/s)+
          2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*(V^(n-1))^2/
          (U^(1/2:ℝ)*X^2)*s⁻¹*(s^(1/2:ℝ)*s^(-(1/2):ℝ)) := by ring
      _ = _ := by rw [hss,mul_one]
  have heTotal : (s/U)^(1/2:ℝ)*(x/(X*s)*s^(-2:ℝ)+
      2*Y^2/(X^2*s)*(s^(-(1/2):ℝ)*V^(-3*n))+2/(X^2*s)*R) =
      s^(d-1/2)/(U^(1/2:ℝ)*X)+
      2*V^(n-2)/(U^(1/2:ℝ)*X^2)*s⁻¹+
      2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(n-1)/(U^(1/2:ℝ)*X^2)*s^(d+1/2)+
      2*(k*V^(2*n/(d+2)))^(-(1/2):ℝ)*V^(2*n-2)/(U^(1/2:ℝ)*X^2)*s⁻¹ := by
    rw [mul_add,mul_add,heA,heB,heC]
    ring
  dsimp only [X] at heTotal
  nlinarith only [hbase,henv,heTotal]

end CriticalCollapse.MiscBGA
