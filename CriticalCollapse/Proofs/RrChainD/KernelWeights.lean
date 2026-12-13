module

public import CriticalCollapse.Proofs.RrChainD.PowerIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): compare a
nonnegative lower-scale power with the current-scale weighted norm. -/
theorem strip2G_twoScaleMonomial {T U R x y b theta : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hUR : U ≤ R) (hR1 : R ≤ 1)
    (hx : 0 ≤ x) (htheta : 0 ≤ theta) (he : theta+b ≤ x+y) :
    T ^ x * U ^ y ≤ R ^ theta * U ^ b := by
  have hU : 0 < U := hT.trans_le hTU
  calc
    T ^ x * U ^ y ≤ U ^ x * U ^ y := by gcongr
    _ = U ^ (x+y) := (Real.rpow_add hU _ _).symm
    _ ≤ U ^ (theta+b) := Real.rpow_le_rpow_of_exponent_ge hU (hUR.trans hR1) he
    _ = U ^ theta * U ^ b := Real.rpow_add hU _ _
    _ ≤ R ^ theta * U ^ b := by gcongr

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): source width
powers give an explicit coefficient for every monomial of the composed
scalar kernel, with all scales retained. -/
theorem strip2G_widthTimeMonomial {T U R W K rho p s t b theta N : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hUR : U ≤ R) (hR1 : R ≤ 1)
    (hW : 0 ≤ W) (hK : 1 ≤ K) (hwidth : W ≤ K*T^rho)
    (hp : 0 ≤ p) (hpN : p ≤ N) (hx : 0 ≤ rho*p+t)
    (htheta : 0 ≤ theta) (he : theta+b ≤ rho*p+t+s) :
    W ^ p * T ^ t * U ^ s ≤ K ^ N * R ^ theta * U ^ b := by
  have hK0 : 0 ≤ K := by linarith
  have hU : 0 < U := hT.trans_le hTU
  have hR : 0 < R := hU.trans_le hUR
  have hpow : W ^ p ≤ K ^ p * T ^ (rho*p) := by
    have H := Real.rpow_le_rpow hW hwidth hp
    rwa [Real.mul_rpow hK0 (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le] at H
  calc
    W ^ p * T ^ t * U ^ s ≤ (K ^ p * T ^ (rho*p)) * T ^ t * U ^ s := by gcongr
    _ = K ^ p * (T ^ (rho*p+t) * U ^ s) := by rw [Real.rpow_add hT]; ring
    _ ≤ K ^ N * (R ^ theta * U ^ b) := by
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK hpN)
        (strip2G_twoScaleMonomial hT hTU hUR hR1 hx htheta he)
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): exact positivity
of the absorption margin for every real m>=4 and a>=3/4, hence every
source integer n>=4. -/
theorem strip2G_absorptionMargin {a m : ℝ} (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) :
    0 < (a+1)/2 - (a+2)/(2*m) := by
  have H := div_le_div_of_nonneg_left (by linarith : 0 ≤ a+2)
    (by norm_num : (0 : ℝ) < 8) (by linarith : 8 ≤ 2*m)
  linarith

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): all four
monomials of the composed square-root scalar transport kernel integrate
with the explicit gain R^theta. The coefficient is fixed before the
cone and the outgoing scale; no scalar estimate is assumed. -/
theorem strip2G_composedKernelPolynomialIntegral {u v R W K a m : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hUR : |u| ≤ R) (hR1 : R ≤ 1)
    (hW : 0 ≤ W) (hK : 1 ≤ K) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W ≤ K*|v|^((a+2)/(2*m))) :
    (∫ s in u..v,
      W*|s|^(2*a+(3 : ℝ)/2) + W^m*|s|^a +
      W^(2*m)*|s|^(a-(1 : ℝ)/2) + W^(3*m-1)*|s|^(-2 : ℝ)) ≤
      4*K^(3*m)*R^((a+1)/2-(a+2)/(2*m))*|u|^(a+(3 : ℝ)/2) := by
  let rho := (a+2)/(2*m)
  let theta := (a+1)/2-rho
  have hT : 0 < |v| := abs_pos.mpr hv.ne
  have hTU : |v| ≤ |u| := by rw [abs_of_neg hv, abs_of_neg (huv.trans_lt hv)]; linarith
  have hrho : 0 ≤ rho := by dsimp [rho]; positivity
  have hrhom : rho*m = (a+2)/2 := by dsimp [rho]; field_simp
  have ht : 0 ≤ theta := (strip2G_absorptionMargin ha hm).le
  have h1 := strip2G_widthTimeMonomial hT hTU hUR hR1 hW hK hwidth
    (p := 1) (s := 2*a+(5 : ℝ)/2) (t := 0) (b := a+(3 : ℝ)/2)
    (theta := theta) (N := 3*m) (by norm_num) (by linarith)
    (by change 0 ≤ rho*1+0; nlinarith only [hrho]) ht (by dsimp [theta]; linarith)
  have h2 := strip2G_widthTimeMonomial hT hTU hUR hR1 hW hK hwidth
    (p := m) (s := a+1) (t := 0) (b := a+(3 : ℝ)/2)
    (theta := theta) (N := 3*m) (by linarith) (by linarith)
    (by nlinarith [hrhom]) ht (by dsimp [theta]; nlinarith [hrhom])
  have h3 := strip2G_widthTimeMonomial hT hTU hUR hR1 hW hK hwidth
    (p := 2*m) (s := a+(1 : ℝ)/2) (t := 0) (b := a+(3 : ℝ)/2)
    (theta := theta) (N := 3*m) (by linarith) (by linarith)
    (by nlinarith [hrhom]) ht (by dsimp [theta]; nlinarith [hrhom])
  have h4 := strip2G_widthTimeMonomial hT hTU hUR hR1 hW hK hwidth
    (p := 3*m-1) (s := 0) (t := -1) (b := a+(3 : ℝ)/2)
    (theta := theta) (N := 3*m) (by linarith) (by linarith)
    (by dsimp [theta] at ht; nlinarith [hrhom]) ht (by dsimp [theta]; nlinarith [hrhom])
  norm_num only [Real.rpow_one, Real.rpow_zero, mul_one, one_mul, mul_zero, add_zero] at h1 h2 h3 h4
  have hunit (p : ℝ) (hp : 0 ≤ p) : (∫ s in u..v, |s|^p) ≤ |u|^(p+1) :=
    (strip2_powerIntegralUpper huv hv (by linarith)).trans
      (div_le_self (by positivity) (by linarith))
  have hi1 := mul_le_mul_of_nonneg_left (hunit (2*a+(3 : ℝ)/2) (by linarith)) hW
  have hi2 := mul_le_mul_of_nonneg_left (hunit a (by linarith)) (Real.rpow_nonneg hW m)
  have hi3 := mul_le_mul_of_nonneg_left (hunit (a-(1 : ℝ)/2) (by linarith)) (Real.rpow_nonneg hW (2*m))
  have hi4 := mul_le_mul_of_nonneg_left
    (strip2_powerIntegralLowerScale huv hv (show (-2 : ℝ) < -1 by norm_num))
    (Real.rpow_nonneg hW (3*m-1))
  have hi1' : W*(∫ s in u..v, |s|^(2*a+(3 : ℝ)/2)) ≤
      K^(3*m)*R^theta*|u|^(a+(3 : ℝ)/2) := by
    have he : 2*a+(3 : ℝ)/2+1 = 2*a+(5 : ℝ)/2 := by ring
    rw [he] at hi1
    exact hi1.trans h1
  have hi2' := hi2.trans h2
  have hi3' : W^(2*m)*(∫ s in u..v, |s|^(a-(1 : ℝ)/2)) ≤
      K^(3*m)*R^theta*|u|^(a+(3 : ℝ)/2) := by
    have he : a-(1 : ℝ)/2+1 = a+(1 : ℝ)/2 := by ring
    rw [he] at hi3
    exact hi3.trans h3
  have ep : (-2 : ℝ)+1 = -1 := by norm_num
  rw [ep] at hi4
  norm_num only [neg_neg, div_one] at hi4
  have hi4' := hi4.trans h4
  have I1 := (strip2_powerIntegrable huv hv (2*a+(3 : ℝ)/2)).const_mul W
  have I2 := (strip2_powerIntegrable huv hv a).const_mul (W^m)
  have I3 := (strip2_powerIntegrable huv hv (a-(1 : ℝ)/2)).const_mul (W^(2*m))
  have I4 := (strip2_powerIntegrable huv hv (-2 : ℝ)).const_mul (W^(3*m-1))
  rw [intervalIntegral.integral_add (I1.add I2 |>.add I3) I4,
    intervalIntegral.integral_add (I1.add I2) I3, intervalIntegral.integral_add I1 I2]
  simp only [intervalIntegral.integral_const_mul]
  change _ ≤ 4*K^(3*m)*R^theta*|u|^(a+(3 : ℝ)/2)
  linarith only [hi1',hi2',hi3',hi4']

end CriticalCollapse.RrChainD
