module

public import CriticalCollapse.Proofs.RiiOwnerB.RadiusSecond

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

private theorem first_unit_power {t p q : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) (hqp : q ≤ p) : t^p ≤ t^q := by
  by_cases hz : t = 0
  · subst t
    rw [Real.zero_rpow (by linarith : p ≠ 0),Real.zero_rpow hq.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne ht (Ne.symm hz)) ht1 hqp

/-- Graph node STRIP2-G, G2 (STRIP2-CLOSE section 4.3): all
Raychaudhuri product terms fit the three printed second-radius weights.
This is an exact all-real-parameter proof including the closed seam,
with nonnegative majorants rather than a decomposition of the fields. -/
theorem first_radius_second_majorant {U t a n : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hn : 2 ≤ n) :
    (U^(a+2)+t^(2*n-1))*(U^(a+1)+t^(n-1-n/(a+2)))+
      U*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))^2 ≤
      5*(U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)) := by
  have hH : 0 < a+2 := by linarith
  have hfrac : n/(a+2) ≤ n-1 := (div_le_iff₀ hH).mpr (by
    nlinarith [mul_nonneg ha (show 0 ≤ n-1 by linarith)])
  have hb : 0 ≤ n-1-n/(a+2) := by linarith
  have hfirst : U^(a+2)*U^(a+1) = U^(2*a+3) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have hthird : t^(2*n-1)*U^(a+1) ≤ t^(2*n-2) := by
    calc
      _ ≤ t^(2*n-1) := mul_le_of_le_one_right (Real.rpow_nonneg ht _)
        (Real.rpow_le_one hU.le hU1 (by linarith))
      _ ≤ _ := first_unit_power ht ht1 (by linarith) (by linarith)
  have hfourth : t^(2*n-1)*t^(n-1-n/(a+2)) ≤ t^(2*n-2) := by
    rw [← Real.rpow_add' ht (by linarith : 2*n-1+(n-1-n/(a+2)) ≠ 0)]
    exact first_unit_power ht ht1 (by linarith) (by linarith)
  have hDP : (U^(a+2)+t^(2*n-1))*(U^(a+1)+t^(n-1-n/(a+2))) ≤
      U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+2*t^(2*n-2) := by
    rw [add_mul,mul_add,mul_add,hfirst]
    linarith only [hthird,hfourth]
  have he1 : U*(U^(a+1))^2 = U^(2*a+3) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
    nth_rw 1 [← Real.rpow_one U]
    rw [← Real.rpow_add hU]
    congr 1; ring
  have he2 : U*(U^(-(1/2) : ℝ))^2 = 1 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ hU.ne'
  have he3 : (t^(n-1))^2 = t^(2*n-2) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht]
    congr 1; ring
  have he4 : U*(t^(n-1)*U^(-(1/2) : ℝ))^2 = t^(2*n-2) := by
    calc
      _ = (t^(n-1))^2*(U*(U^(-(1/2) : ℝ))^2) := by ring
      _ = _ := by rw [he2,he3,mul_one]
  have hP : U*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))^2 ≤
      2*U^(2*a+3)+2*t^(2*n-2) := by
    have hh := mul_le_mul_of_nonneg_left
      (show (U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))^2 ≤
        2*(U^(a+1))^2+2*(t^(n-1)*U^(-(1/2) : ℝ))^2 by
          nlinarith only [sq_nonneg (U^(a+1)-t^(n-1)*U^(-(1/2) : ℝ))]) hU.le
    have he : U*(2*(U^(a+1))^2+2*(t^(n-1)*U^(-(1/2) : ℝ))^2) =
        2*U^(2*a+3)+2*t^(2*n-2) := by
      calc
        _ = 2*(U*(U^(a+1))^2)+2*(U*(t^(n-1)*U^(-(1/2) : ℝ))^2) := by ring
        _ = _ := by rw [he1,he4]
    exact hh.trans_eq he
  have hrest : 0 ≤ 2*U^(2*a+3)+4*(U^(a+2)*t^(n-1-n/(a+2)))+t^(2*n-2) := by
    exact add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg ht _))))
      (Real.rpow_nonneg ht _)
  linarith only [hDP,hP,hrest]

/-- Graph node STRIP2-G, G2 (STRIP2-CLOSE section 4.3): the
actual within-domain Raychaudhuri equation supplies the complete second
radius bound from the first lapse/scalar and zeroth geometric rows.
The exact identity is imported from landed RiiOwnerB calculus. This
analytic helper does not replace a complete named predecessor contract. -/
theorem first_radius_second_from_solution {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {L U t a n C : ℝ}
    (hsol : IsDoubleNullSolution 2 L D Omega2 r phi)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hn : 2 ≤ n) (hC : 1 ≤ C)
    (hr : |r p| ≤ C*U)
    (hrv : |partialV D r p| ≤ C*(U^(a+2)+t^(2*n-1)))
    (hl : |partialV D (fun q => Real.log (Omega2 q)) p| ≤
      C*(U^(a+1)+t^(n-1-n/(a+2))))
    (hphi : |partialV D phi p| ≤ C*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))) :
    |partialV D (partialV D r) p| ≤
      (5*C^3)*(U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)) := by
  have hC0 : 0 ≤ C := by linarith
  have hD : 0 ≤ U^(a+2)+t^(2*n-1) :=
    add_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg ht _)
  have hP : 0 ≤ U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ) :=
    add_nonneg (Real.rpow_nonneg hU.le _)
      (mul_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg hU.le _))
  have hL : 0 ≤ U^(a+1)+t^(n-1-n/(a+2)) :=
    add_nonneg (Real.rpow_nonneg hU.le _) (Real.rpow_nonneg ht _)
  have hprod1 := mul_le_mul hl hrv (abs_nonneg _) (mul_nonneg hC0 hL)
  have hphipow := pow_le_pow_left₀ (abs_nonneg _) hphi 2
  have hprod2 := mul_le_mul hr hphipow (sq_nonneg _) (mul_nonneg hC0 hU.le)
  have hCC : C^2 ≤ C^3 := by nlinarith [sq_nonneg C,mul_nonneg (sq_nonneg C) (show 0 ≤ C-1 by linarith)]
  have hprod1' : |partialV D (fun q => Real.log (Omega2 q)) p| *|partialV D r p| ≤
      C^3*((U^(a+2)+t^(2*n-1))*(U^(a+1)+t^(n-1-n/(a+2)))) := by
    apply hprod1.trans
    have hh := mul_le_mul_of_nonneg_right hCC (mul_nonneg hD hL)
    convert hh using 1 <;> ring
  have hprod2' : |r p| *|partialV D phi p|^2 ≤
      C^3*(U*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))^2) := by
    convert hprod2 using 1 <;> ring
  rw [(RiiOwnerB.raychaudhuri_secondPartials hsol hp).2]
  have htri := abs_sub
    (partialV D (fun q => Real.log (Omega2 q)) p*partialV D r p)
    (r p*partialV D phi p^2)
  rw [abs_mul,abs_mul,abs_pow] at htri
  have hh := htri.trans (add_le_add hprod1' hprod2')
  have hmajor := mul_le_mul_of_nonneg_left
    (first_radius_second_majorant hU hU1 ht ht1 ha hn) (pow_nonneg hC0 3)
  nlinarith only [hh,hmajor]

end CriticalCollapse.RiiEps
