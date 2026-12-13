module

public import CriticalCollapse.Proofs.RiiOwnerB.IncomingAsymptotic
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseCancellation

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set GarfEight

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3, errors (d) and (e).
Replacing the actual matching radius by half the incoming time preserves
the weighted third-scalar trace error after the corrected Jacobian. -/
theorem firstStrip_thirdScalarMatchingWeight {b V c m N H J a R C K F : ℝ}
    (hb : b < 0) (hV : V < 0) (hm : 3 ≤ m) (hmN : m ≤ N) (hc : |c| ≤ 1)
    (hJ : Real.exp (-3*H) ≤ J) (hC : 0 ≤ C)
    (hR : |b|/4 ≤ R) (hRhi : R ≤ |b|)
    (hRErr : |R-|b|/2| ≤ C*|b|^(a+2)) (hCurve : |b|^(a+1) ≤ K*|V|) :
    let B := Real.exp (-3*H)*iteratedDerivWithin 3 (chartPhi c m b) (Iio 0) V
    |F-B| ≤ C*(|V|^(m-2)*|b|^(-(1/2):ℝ)) →
    |Real.sqrt R*F-Real.sqrt (|b|/2)*B| ≤ (C+12*C*J*N^3*K)*|V|^(m-2) := by
  intro B hF
  have hb₀ := abs_pos.mpr hb.ne
  have hV₀ := abs_pos.mpr hV.ne
  have hJ₀ := (Real.exp_pos (-3*H)).le.trans hJ
  have hN₀ : 0 ≤ N := by linarith only [hm,hmN]
  have hB : |B| ≤ 12*J*N^3*(|V|^(m-3)*|b|^(-(1/2):ℝ)) := by
    dsimp only [B]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul hJ (firstStrip_garfThirdScalarBound hm hmN hc hb hV)
      (abs_nonneg _) hJ₀
    exact h.trans_eq (by ring)
  have hsErr : |Real.sqrt R-Real.sqrt (|b|/2)| ≤ C*|b|^(a+3/2) := by
    have h := RiiOwnerB.radius_sqrt_difference (Rb := |b|/2) (q := a) (C := C/2) hb₀ hR
      (by linarith only [hb₀]) (by positivity)
      (by simpa only [show 2*(C/2)=C by ring] using hRErr)
    simpa only [show 2*(C/2)=C by ring] using h
  have hFErr : |Real.sqrt R*(F-B)| ≤ C*|V|^(m-2) := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg R)]
    calc
      _ ≤ Real.sqrt (|b|)*(C*(|V|^(m-2)*|b|^(-(1/2):ℝ))) :=
        mul_le_mul (Real.sqrt_le_sqrt hRhi) hF (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = C*|V|^(m-2) := by
        rw [Real.sqrt_eq_rpow]
        calc
          _ = C*|V|^(m-2)*(|b|^(1/2:ℝ)*|b|^(-(1/2):ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hb₀]; norm_num
  have hRadiusTerm :
      abs ((Real.sqrt R-Real.sqrt (|b|/2))*B) ≤ (12*C*J*N^3*K)*|V|^(m-2) := by
    rw [abs_mul]
    calc
      _ ≤ (C*|b|^(a+3/2))*(12*J*N^3*(|V|^(m-3)*|b|^(-(1/2):ℝ))) :=
        mul_le_mul hsErr hB (abs_nonneg _) (by positivity)
      _ = (12*C*J*N^3*|V|^(m-3))*|b|^(a+1) := by
        calc
          _ = (12*C*J*N^3*|V|^(m-3))*(|b|^(a+3/2)*|b|^(-(1/2):ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add hb₀]; congr 2; ring
      _ ≤ (12*C*J*N^3*|V|^(m-3))*(K*|V|) := mul_le_mul_of_nonneg_left hCurve (by positivity)
      _ = (12*C*J*N^3*K)*|V|^(m-2) := by
        calc
          _ = (12*C*J*N^3*K)*(|V|^(m-3)*|V|^(1:ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hV₀]; congr 2; ring
  rw [show Real.sqrt R*F-Real.sqrt (|b|/2)*B =
      Real.sqrt R*(F-B)+(Real.sqrt R-Real.sqrt (|b|/2))*B by ring]
  exact (abs_add_le _ _).trans ((add_le_add hFErr hRadiusTerm).trans_eq (by ring))


/-- RR-64-B2-SIDES, RR-64-B-C23 §5.2. The weighted C3 scalar
oscillation and matching trace give the printed pure outgoing row.
The singular integrated weight is absorbed by the matching power. -/
theorem firstStrip_thirdScalarFromMatchingWeight {u b W a m K O T F G : ℝ}
    (hb : b < 0) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hK : 0 ≤ K) (hO : 0 ≤ O) (hT : 0 ≤ T)
    (hCurve : W^m ≤ K*|b|)
    (hOsc : |F-G| ≤ O*(|u|^(3*a+7/2)+W^(2*m-3)*|b|^(-1:ℝ)+
      W^(m-2)*|b|^(-(1/2):ℝ)*|u|^(a+3/2)))
    (hTrace : |G| ≤ T*(W^(m-3)+W^(m-2))) :
    |F| ≤ (O*(1+K)+2*T)*
      (|u|^(3*a+7/2)+W^(m-3)+W^(m-2)*|b|^(-(1/2):ℝ)*|u|^(a+3/2)) := by
  let P := |u|^(3*a+7/2)
  let Q := W^(m-2)*|b|^(-(1/2):ℝ)*|u|^(a+3/2)
  let R := W^(m-3)
  have hDiv : W^m*|b|^(-1:ℝ) ≤ K := by
    rw [Real.rpow_neg_one,← div_eq_mul_inv,div_le_iff₀ (abs_pos.mpr hb.ne)]
    exact hCurve
  have hBulk : W^(2*m-3)*|b|^(-1:ℝ) ≤ K*R := by
    calc
      _ = R*(W^m*|b|^(-1:ℝ)) := by
        dsimp only [R]
        rw [← mul_assoc,← Real.rpow_add hW,show m-3+m=2*m-3 by ring]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hDiv (by dsimp only [R]; positivity)).trans_eq (mul_comm _ _)
  have hTrace' : |G| ≤ 2*T*R := by
    apply hTrace.trans
    have hWeak : W^(m-2) ≤ R := Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith)
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hWeak) hT).trans_eq (by ring)
  have hOsc' : |F-G| ≤ O*(P+K*R+Q) :=
    hOsc.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hBulk) le_rfl) hO)
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  change |F| ≤ (O*(1+K)+2*T)*(P+R+Q)
  calc
    |F| = |(F-G)+G| := by rw [sub_add_cancel]
    _ ≤ |F-G|+|G| := abs_add_le _ _
    _ ≤ O*(P+K*R+Q)+2*T*R := add_le_add hOsc' hTrace'
    _ ≤ _ := by
      apply le_of_sub_nonneg
      have H : 0 ≤ (O*K+2*T)*(P+Q)+O*R := by positivity
      convert H using 1
      ring

end CriticalCollapse.EpsChainB
