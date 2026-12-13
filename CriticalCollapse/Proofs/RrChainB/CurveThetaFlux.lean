module

public import CriticalCollapse.Proofs.RrChainB.CurveData

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- Graph node RR-64-A (A3), RR-64A-CLOSE §2.1. The outgoing scalar
flux is controlled by the radius, first scalar jet, and slope bounds on the
matching curve. Multiplication by the outgoing coordinate magnitude puts
all errors at the common relative scale `U ^ (2 - α)`. -/
theorem rr64A_curveThetaFlux {c U Y r p f A B : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hY : 0 < Y) (hYU : Y ≤ U)
    (hc : |c| ≤ 1) (hα : 0 ≤ c^2*(c^2+1))
    (hα' : c^2*(c^2+1) ≤ 2) (hp : 1/4 ≤ p)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : Real.sqrt (Y/U) ≤ B*U^(2-c^2*(c^2+1)))
    (hr : |r-(U-Y)/2| ≤ A*U^3)
    (hp' : |p-1/2| ≤ A*U^(2-c^2*(c^2+1)))
    (hf : |f-c/(Y+Real.sqrt (U*Y))| ≤ A*U^(1-c^2*(c^2+1))) :
    |r*f^2/p-c^2/Y| ≤
      (2*((2*A+B)*(1+(A+B))^2+(A+B)*(2+(A+B))+2*A))*
        U^(2-c^2*(c^2+1))/Y := by
  let α := c^2*(c^2+1)
  let T := U^(2-α)
  let Z := Real.sqrt (U*Y)
  let s := Real.sqrt (Y/U)
  let q := Z*f
  let k := 2*r/U
  let d := 2*p
  have hT : 0 ≤ T := Real.rpow_nonneg hU.le _
  have hT1 : T ≤ 1 := Real.rpow_le_one hU.le hU1 (sub_nonneg.mpr hα')
  have hZ : 0 < Z := Real.sqrt_pos.2 (mul_pos hU hY)
  have hZsq : Z^2 = U*Y := Real.sq_sqrt (by positivity)
  have hZle : Z ≤ U := by
    calc
      Z ≤ Real.sqrt (U*U) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hYU hU.le)
      _ = U := by rw [← pow_two, Real.sqrt_sq hU.le]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s^2 = Y/U := Real.sq_sqrt (by positivity)
  have hs1 : s ≤ 1 := by
    have h := (div_le_one hU).2 hYU
    nlinarith only [hsSq, hs0, h, mul_nonneg hs0 (show 0 ≤ s+1 by positivity)]
  have hZY : Z*s = Y := by
    dsimp only [Z,s]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ U*Y),
      show U*Y*(Y/U) = Y^2 by field_simp, Real.sqrt_sq hY.le]
  have hg : Z*(c/(Y+Z)) = c/(1+s) := by
    rw [← hZY]
    field_simp [hZ.ne', show 1+s ≠ 0 by positivity, show Z*s+Z ≠ 0 by positivity]
    <;> ring
  have hq : |q-c| ≤ (A+B)*T := by
    have hF := mul_le_mul_of_nonneg_left hf hZ.le
    have hpow : U*U^(1-α) = T := by
      nth_rw 1 [← Real.rpow_one U]
      rw [← Real.rpow_add hU]
      congr 1
      ring
    have hq₁ : |q-c/(1+s)| ≤ A*T := by
      rw [← hg, show q-Z*(c/(Y+Z)) = Z*(f-c/(Y+Z)) by dsimp [q]; ring,
        abs_mul, abs_of_pos hZ]
      refine hF.trans ?_
      calc
        Z*(A*U^(1-α)) ≤ U*(A*U^(1-α)) := mul_le_mul_of_nonneg_right hZle (by positivity)
        _ = A*T := by rw [← hpow]; ring
    have hq₂ : |c/(1+s)-c| ≤ B*T := by
      rw [show c/(1+s)-c = -(c*s)/(1+s) by field_simp; ring,
        abs_div, abs_neg, abs_mul, abs_of_nonneg hs0, abs_of_pos (by positivity : 0 < 1+s)]
      calc
        |c| * s/(1+s) ≤ s := (div_le_iff₀ (by positivity)).2 (by nlinarith only [hc, hs0])
        _ ≤ B*T := hs
    exact (abs_sub_le _ _ _).trans (by rw [add_mul]; exact add_le_add hq₁ hq₂)
  have hqAbs : |q| ≤ 1+(A+B) := by
    have h := abs_add_le (q-c) c
    rw [sub_add_cancel] at h
    linarith only [h,hc,hq,mul_le_of_le_one_right (add_nonneg hA hB) hT1]
  have hk : |k-1| ≤ (2*A+B)*T := by
    have hk₁ : |k-(1-Y/U)| ≤ 2*A*T := by
      have hU2 : U^2 ≤ T := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by have := hα; dsimp [α]; linarith)
      calc
        _ = (2/U) * |r-(U-Y)/2| := by
          rw [show k-(1-Y/U) = (2/U)*(r-(U-Y)/2) by dsimp [k]; field_simp,
            abs_mul, abs_of_pos (by positivity : 0 < 2/U)]
        _ ≤ (2/U)*(A*U^3) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = 2*A*U^2 := by field_simp
        _ ≤ 2*A*T := mul_le_mul_of_nonneg_left hU2 (by positivity)
    have hk₂ : |1-Y/U-1| ≤ B*T := by
      rw [show 1-Y/U-1 = -(Y/U) by ring, abs_neg, abs_of_pos (div_pos hY hU), ← hsSq]
      exact (by nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs1)] : s^2 ≤ s).trans hs
    exact (abs_sub_le _ _ _).trans (by rw [add_mul]; exact add_le_add hk₁ hk₂)
  have hd : |d-1| ≤ 2*A*T := by
    rw [show d-1 = 2*(p-1/2) by dsimp [d]; ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp' (by norm_num : (0:ℝ)≤2)
  have hdpos : 0 < d := by dsimp [d]; linarith
  have hq2 : |q| ^ 2 ≤ (1+(A+B))^2 := by gcongr
  have hqc : |q+c| ≤ 2+(A+B) := (abs_add_le _ _).trans (by linarith only [hqAbs,hc])
  have hc2 : |c| ^ 2 ≤ 1^2 := by gcongr
  let M := (2*A+B)*(1+(A+B))^2+(A+B)*(2+(A+B))+2*A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsum : |k*q^2 - d*c^2| ≤ M*T := by
    rw [show k*q^2-d*c^2 = ((k-1)*q^2+(q-c)*(q+c))-(d-1)*c^2 by ring]
    calc
      _ ≤ |(k-1)*q^2+(q-c)*(q+c)| + |(d-1)*c^2| := abs_sub _ _
      _ ≤ |(k-1)*q^2| + |(q-c)*(q+c)| + |(d-1)*c^2| := add_le_add_left (abs_add_le _ _) _
      _ ≤ ((2*A+B)*T)*(1+(A+B))^2+((A+B)*T)*(2+(A+B))+(2*A*T)*1^2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
        gcongr
      _ = M*T := by dsimp only [M]; ring
  have heq : r*f^2/p-c^2/Y = (k*q^2-d*c^2)/(d*Y) := by
    dsimp only [k,q,d]
    rw [mul_pow, hZsq]
    have hp0 : p ≠ 0 := by linarith
    field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos hdpos hY)]
  calc
    _ ≤ M*T/(d*Y) := div_le_div_of_nonneg_right hsum (by positivity)
    _ ≤ 2*M*T/Y := by
      rw [← div_div]
      apply div_le_div_of_nonneg_right _ hY.le
      apply (div_le_iff₀ hdpos).2
      have hdl : 1 ≤ 2*d := by dsimp [d]; linarith
      nlinarith only [mul_le_mul_of_nonneg_right hdl (mul_nonneg hM hT)]

end CriticalCollapse.RrChainB
