module

public import CriticalCollapse.Proofs.GarfEight.Chart
public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.GarfThirdFormula
public import CriticalCollapse.Proofs.RrChainD.PowerIntegrals

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set GarfEight

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3. The Garfinkle boundary lapse
and the matching-endpoint part of the third-scalar integral cancel.
The remaining leading term is evaluated at the current incoming time.
The common corrected-chart Jacobian is kept with both boundary jets. -/
theorem firstStrip_thirdLapseLeadingCancellation {a b W c m H : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hW : W < 0)
    (hm : 0 < m) (hc : 2*m*c^2 = 2*m-1) :
    let A := Real.exp (-3*H)*iteratedDerivWithin 3
      (fun v => Real.log (chartLapse c m b v)) (Iio 0) W
    let B := Real.exp (-3*H)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) W
    A + (c*B*|b|^(1/2:ℝ))*(∫ t in a..b, |t|^(-(3/2):ℝ)) =
      -2*c*B*|b|^(1/2:ℝ)*|a|^(-(1/2):ℝ) := by
  intro A B
  have hCancel := garfEight_chartThirdCancellation c m hm hc hb hW
  have hAB : A+2*c*B=0 := by
    dsimp [A,B]
    calc
      _ = Real.exp (-3*H) * (iteratedDerivWithin 3
        (fun v => Real.log (chartLapse c m b v)) (Iio 0) W +
          2*c*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) W) := by ring
      _ = 0 := by rw [hCancel,mul_zero]
  have hI := RrChainD.strip2_powerIntegral hab hb
    (show (-(3/2):ℝ) ≠ -1 by norm_num)
  have hprod : |b|^(1/2:ℝ)*|b|^(-(1/2):ℝ)=1 := by
    rw [← Real.rpow_add (abs_pos.mpr hb.ne)]
    norm_num
  rw [hI,show -(3/2:ℝ)+1 = -(1/2) by norm_num]
  calc
    _ = (A+2*c*B) - 2*c*B*|b|^(1/2:ℝ)*|a|^(-(1/2):ℝ) := by
      linear_combination 2 * c * B * hprod
    _ = _ := by rw [hAB,zero_sub]; ring

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3. The fixed-incoming Garfinkle
third scalar jet is uniformly bounded at every real index in [3,N].
The estimate keeps the uncorrected outgoing weight and the negative
half-power of the matching time. -/
theorem firstStrip_garfThirdScalarBound {N m c b W : ℝ} (hm : 3 ≤ m)
    (hmN : m ≤ N) (hc : |c| ≤ 1) (hb : b < 0) (hW : W < 0) :
    |iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) W| ≤
      12*N^3*|W|^(m-3)*|b|^(-(1/2):ℝ) := by
  let s := Real.sqrt |b|
  let z := (-W)^m
  let q := z/(s+z)
  have hs : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr hb.ne)
  have hWpos : 0 < -W := neg_pos.mpr hW
  have hz : 0 < z := Real.rpow_pos_of_pos hWpos _
  have hn : 0 ≤ N := by linarith only [hm,hmN]
  have hden : 0 < s+z := by positivity
  have hq : 0 ≤ q := div_nonneg hz.le hden.le
  have hq1 : q ≤ 1 := (div_le_one hden).2 (by linarith only [hs])
  have hPhi : EqOn (chartPhi c m b)
      (fun v => 2*c*Real.log 2+(-2*c)*Real.log (s+(-v)^m)) (Iio 0) := by
    intro v hv
    have hvp := neg_pos.mpr (show v < 0 from hv)
    have hroot : Real.sqrt (-chartV m v)=(-v)^m := by
      rw [chartV,neg_neg,Real.sqrt_eq_rpow,← Real.rpow_mul hvp.le,
        show 2*m*(1/2:ℝ)=m by ring]
    change -2*c*Real.log ((Real.sqrt (-b)+Real.sqrt (-chartV m v))/2) = _
    rw [hroot,← abs_of_neg hb,Real.log_div
      (add_pos hs (Real.rpow_pos_of_pos hvp m)).ne' (by norm_num)]
    dsimp [s]
    ring
  have hFormula := RiiOwnerC.Closure3.log_power_third (N := m) hs hW
  have hPoly : |-m*(m-1)*(m-2)+3*m^2*(m-1)*q-2*m^3*q^2| ≤ 6*N^3 := by
    have hM0 : 0 ≤ m := by linarith only [hm]
    have hM1 : 0 ≤ m-1 := by linarith only [hm]
    have hM2 : 0 ≤ m-2 := by linarith only [hm]
    have h1 : m*(m-1)*(m-2) ≤ N^3 := by
      calc
        _ ≤ N*N*N := by gcongr <;> linarith only [hmN]
        _ = _ := by ring
    have h2 : m^2*(m-1)*q ≤ N^3 := by
      calc
        _ ≤ N^2*N*1 := by gcongr <;> linarith only [hmN]
        _ = _ := by ring
    have h3 : m^3*q^2 ≤ N^3 := by
      calc
        _ ≤ N^3*1^2 := by gcongr
        _ = _ := by ring
    have h1₀ : 0 ≤ m*(m-1)*(m-2) := by positivity
    have h2₀ : 0 ≤ m^2*(m-1)*q := by positivity
    have h3₀ : 0 ≤ m^3*q^2 := by positivity
    apply abs_le.mpr
    constructor <;> linarith only [h1,h2,h3,h1₀,h2₀,h3₀]
  have hzpow : z/(-W)^3 = |W|^(m-3) := by
    rw [abs_of_neg hW, Real.rpow_sub hWpos, Real.rpow_ofNat]
  have hFac : z/((-W)^3*(s+z)) ≤ |W|^(m-3)*|b|^(-(1/2):ℝ) := by
    rw [← div_div, hzpow, Real.rpow_neg (abs_nonneg b), ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hs (by linarith only [hz])
  have hLogBound : |iteratedDerivWithin 3 (fun v : ℝ => Real.log (s+(-v)^m)) (Iio 0) W| ≤
      |W|^(m-3)*|b|^(-(1/2):ℝ)*(6*N^3) := by
    rw [hFormula,show
      -m*(m-1)*(m-2)*z/((-W)^3*(s+z))+
        3*m^2*(m-1)*z^2/((-W)^3*(s+z)^2)-
        2*m^3*z^3/((-W)^3*(s+z)^3) =
      (z/((-W)^3*(s+z)))*(-m*(m-1)*(m-2)+3*m^2*(m-1)*q-2*m^3*q^2) by
        dsimp only [q]; field_simp [hWpos.ne',hden.ne']; ring]
    rw [abs_mul,abs_of_pos (by positivity : 0 < z/((-W)^3*(s+z)))]
    exact mul_le_mul hFac hPoly (abs_nonneg _) (by positivity)
  rw [iteratedDerivWithin_congr hPhi hW,iteratedDerivWithin_const_add (by decide : 0 < 3),
    iteratedDerivWithin_const_mul_field,abs_mul,abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0)]
  calc
    _ ≤ (2*1)*(|W|^(m-3)*|b|^(-(1/2):ℝ)*(6*N^3)) := by gcongr <;> norm_num
    _ = _ := by ring

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3. The leading term left at the
current endpoint has the printed third-lapse weight, uniformly in the
real perturbed index and independently of the distance to the seam. -/
theorem firstStrip_thirdLapseEndpointBound {N m c a b W H J : ℝ}
    (hm : 3 ≤ m) (hmN : m ≤ N) (hc : |c| ≤ 1)
    (hb : b < 0) (hW : W < 0) (hJ : Real.exp (-3*H) ≤ J) :
    let B := Real.exp (-3*H)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) W
    |-2*c*B*|b|^(1/2:ℝ)*|a|^(-(1/2):ℝ)| ≤
      24*J*N^3*|W|^(m-3)*|a|^(-(1/2):ℝ) := by
  intro B
  have hJ₀ := (Real.exp_pos (-3*H)).le.trans hJ
  have hn : 0 ≤ N := by linarith only [hm,hmN]
  have hB : |B| ≤ J*(12*N^3*|W|^(m-3)*|b|^(-(1/2):ℝ)) := by
    dsimp [B]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hJ (firstStrip_garfThirdScalarBound hm hmN hc hb hW) (abs_nonneg _) hJ₀
  have hT : |b|^(-(1/2):ℝ)*|b|^(1/2:ℝ)=1 := by
    rw [← Real.rpow_add (abs_pos.mpr hb.ne)]
    norm_num
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ) ≤ 0),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg b) _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
  calc
    _ ≤ 2*1*(J*(12*N^3*|W|^(m-3)*|b|^(-(1/2):ℝ)))*|b|^(1/2:ℝ)*|a|^(-(1/2):ℝ) := by
      gcongr
      norm_num
    _ = (24*J*N^3*|W|^(m-3)*|a|^(-(1/2):ℝ))*(|b|^(-(1/2):ℝ)*|b|^(1/2:ℝ)) := by ring
    _ = _ := by rw [hT,mul_one]

end CriticalCollapse.EpsChainB
