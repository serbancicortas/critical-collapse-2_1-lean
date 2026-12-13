module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripSizes
public import CriticalCollapse.Proofs.Prio10.StandingFirstStripBackground

@[expose] public section

namespace CriticalCollapse.Cond

open Set

set_option autoImplicit false

/-- On the first strip, the denominator in the standing background lapse
bound absorbs the outgoing loss in both difference rows (L.2605–09).
Here z is the absolute paper label and x the absolute incoming time. -/
theorem mainNoncollapsing_firstStripWeightLoss {x z a η : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) (hz : 0 < z) (ha : 2/3 ≤ a) (hη : η ∈ Icc (0:ℝ) a) :
    z^(a-η) ≤ (x^(a+2)+z^a)*x^(-4*η) := by
  have hz0 := Real.rpow_nonneg hz.le a
  have hx0 := Real.rpow_nonneg hx.1.le (a+2)
  have hfac := Real.rpow_nonneg hx.1.le (-4*η)
  by_cases h : z ≤ x^(4:ℝ)
  · calc
      _ ≤ (x^(4:ℝ))^(a-η) := Real.rpow_le_rpow hz.le h (sub_nonneg.mpr hη.2)
      _ = x^(4*(a-η)) := (Real.rpow_mul hx.1.le _ _).symm
      _ ≤ x^((a+2)+(-4*η)) := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
      _ = x^(a+2)*x^(-4*η) := Real.rpow_add hx.1 _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz0) hfac
  · have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx.1 (4:ℝ)) (le_of_not_ge h) (neg_nonpos.mpr hη.1)
    rw [← Real.rpow_mul hx.1.le,show 4*(-η) = -4*η by ring] at hpow
    rw [sub_eq_add_neg,Real.rpow_add hz]
    exact mul_le_mul (le_add_of_nonneg_left hx0) hpow (Real.rpow_nonneg hz.le _) (add_nonneg hx0 hz0)

/-- Algebraic passage from inverse-renormalized-lapse and paired slope
differences to the one-sided physical forcing in the *old* outgoing chart.
The factor J is the ratio of the old inverse Jacobian to the new one.
The L and slope variables on the perturbed side use its own power chart. -/
private theorem pairedSource {J J₀ L Le r re g ge d de W X Y Z Q T C ε : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hJ₀ : 0 ≤ J₀)
    (hL : 0 ≤ L) (hLe : 0 ≤ Le) (hre : 0 ≤ re)
    (hg : 0 < g) (hge : 0 < ge)
    (hJ : J ≤ 1+J₀*ε) (hLeX : Le ≤ X) (hR : re ≤ Y)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hBase : d = L/g) (hNew : de = Le/ge)
    (hSlope : |de-d| ≤ C*ε*W)
    (hInverse : |ge⁻¹-g⁻¹| * Le ≤ C*ε*W)
    (hWeight : g*W ≤ Z) (hRad : |re-r| ≤ ε*Q) (hLQ : L*Q ≤ T) :
    J*Le*re-L*r ≤ ε*(J₀*X*Y+2*C*Z*Y+T) := by
  have hident : Le-L = g*((de-d)-(ge⁻¹-g⁻¹)*Le) := by
    rw [hBase,hNew]
    field_simp
    ring
  have hinv := (mul_le_mul_of_nonneg_right (neg_abs_le (ge⁻¹-g⁻¹)) hLe)
  have hsum : (de-d)-(ge⁻¹-g⁻¹)*Le ≤ 2*C*ε*W := by linarith only [hinv,hInverse,(abs_le.mp hSlope).2]
  have hLL : Le-L ≤ 2*C*ε*Z := by
    rw [hident]
    calc
      _ ≤ g*(2*C*ε*W) := mul_le_mul_of_nonneg_left hsum hg.le
      _ = 2*C*ε*(g*W) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWeight (by positivity)
  have hratio : (J-1)*(Le*re) ≤ (J₀*ε)*(X*Y) :=
    mul_le_mul (by linarith only [hJ]) (mul_le_mul hLeX hR hre hX) (mul_nonneg hLe hre) (by positivity)
  have hprod := mul_le_mul hLL hR hre (by positivity : 0 ≤ 2*C*ε*Z)
  have rh := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hRad) hL
  have hfinal := mul_le_mul_of_nonneg_left hLQ hε
  linarith only [hratio,hprod,rh,hfinal]

/-- Uniform upper bound for the first-strip error in the old chart. This
uses exactly the powers in the paired difference estimates and the two
zero-order lapse bounds, without a logarithmic difference bootstrap. -/
theorem mainNoncollapsing_firstStripPairedForcing {x z a η ε J N C B : ℝ}
    (hx : x ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1)
    (ha : 2/3 ≤ a) (hη : η ∈ Icc (0:ℝ) a) (he : 0 ≤ ε)
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hB : 1 ≤ B)
    {L Le r re g ge d de : ℝ} (hL : 0 ≤ L) (hLe : 0 ≤ Le) (hre : 0 ≤ re)
    (hg : 0 < g) (hge : 0 < ge) (hBase : d = L/g) (hNew : de = Le/ge)
    (hJ : J ≤ 1+N*ε)
    (hO : L ≤ B*x^a) (hOE : Le ≤ B*x^a) (hR : re ≤ B*x)
    (hG : g ≤ B*x^a/(x^(a+2)+z^a))
    (hD : |de-d| ≤ C*ε*(z^(a-η)+x^(a+2-η)))
    (hI : |ge⁻¹-g⁻¹| ≤ C*ε*((z/x)^(a-η)+x^(2-η)))
    (hRad : |re-r| ≤ C*ε*x^(a+2-η)) :
    J*Le*re-L*r ≤ (N*B^2+4*C*B^3+C*B)*ε*x^(a+1-4*η) := by
  let D := x^(a+2)+z^a
  let A := x^(-4*η)
  have hA : 1 ≤ A := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 (by linarith only [hη.1])
  have hDpos : 0 < D := add_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hz.1 _)
  have hx0 := hx.1
  have hz0 := hz.1
  have hApos := zero_lt_one.trans_le hA
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have loss := mainNoncollapsing_firstStripWeightLoss hx hz.1 ha hη
  have other : x^(a+2-η) ≤ D*A := by
    have h := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2
      (show (a+2)+(-4*η) ≤ a+2-η by linarith only [hη.1])
    rw [Real.rpow_add hx.1] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg hz.1.le _)) (zero_le_one.trans hA))
  have hW : z^(a-η)+x^(a+2-η) ≤ 2*(D*A) := by linarith only [loss,other]
  have hW' : z^(a-η)+x^(a+2-η) ≤ 2*B*(D*A) := hW.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hB]) (mul_nonneg hDpos.le (zero_le_one.trans hA)))
  have hI' : ((z/x)^(a-η)+x^(2-η))*x^a ≤ 2*(D*A) := by
    have hpow : (z/x)^(a-η)*x^a = z^(a-η)*x^η := by
      rw [Real.div_rpow hz.1.le hx.1.le]
      rw [div_mul_eq_mul_div,div_eq_iff (Real.rpow_pos_of_pos hx.1 _).ne',mul_assoc,← Real.rpow_add hx.1,show η+(a-η) = a by ring]
    rw [add_mul,hpow,← Real.rpow_add hx.1,show 2-η+a = a+2-η by ring]
    exact (add_le_add (mul_le_of_le_one_right (Real.rpow_nonneg hz.1.le _) (Real.rpow_le_one hx.1.le hx.2 hη.1)) le_rfl).trans hW
  have hInverse : |ge⁻¹-g⁻¹| * Le ≤ C*ε*(2*B*(D*A)) := by
    have hi := mul_le_mul hI hOE hLe (by positivity)
    calc
      _ ≤ _ := hi
      _ = (C*ε*B)*(((z/x)^(a-η)+x^(2-η))*x^a) := by ring
      _ ≤ (C*ε*B)*(2*(D*A)) := mul_le_mul_of_nonneg_left hI' (by positivity)
      _ = _ := by ring
  have hWeight : g*(2*B*(D*A)) ≤ 2*B^2*x^a*A := by
    have h := (le_div_iff₀ hDpos).mp hG
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (show 0 ≤ 2*B by linarith) (zero_le_one.trans hA))]
  have hQ : L*(C*x^(a+2-η)) ≤ C*B*x^(a+1-4*η) := by
    have h := mul_le_mul_of_nonneg_right hO (mul_nonneg hC (Real.rpow_nonneg hx.1.le (a+2-η)))
    calc
      _ ≤ _ := h
      _ = C*B*x^(a+(a+2-η)) := by rw [Real.rpow_add hx.1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith only [ha,hη.1])) (by positivity)
  have h := pairedSource he hC hN hL hLe hre hg hge hJ hOE hR (by positivity)
    (by positivity : 0 ≤ 2*B^2*x^a*A) hBase hNew
    (hD.trans (mul_le_mul_of_nonneg_left hW' (by positivity))) hInverse hWeight
    (by simpa only [mul_left_comm C ε,mul_assoc] using hRad) hQ
  have hpow : x^(a+1-4*η) = x^a*x*A := by
    rw [show a+1-4*η = (a+1)+(-4*η) by ring,Real.rpow_add hx.1,Real.rpow_add hx.1,Real.rpow_one]
  rw [hpow] at h ⊢
  have hJloss := mul_le_mul_of_nonneg_left hA (show 0 ≤ N*B^2*ε*x^a*x by positivity)
  nlinarith only [h,hJloss]

end CriticalCollapse.Cond
