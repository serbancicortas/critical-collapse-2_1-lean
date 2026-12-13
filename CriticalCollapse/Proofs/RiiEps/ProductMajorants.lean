module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE2-M (review C4): multiplication of nonnegative
majorants retains one half-power of the outgoing coordinate. The two exponents
may be negative, as needed for the radius factor. -/
theorem two_weight_product {U d A B F G a b c e : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hab : a ≤ b) (hce : c ≤ e)
    (hF : |F| ≤ A*(U^(-a)+d*U^(-b)))
    (hG : |G| ≤ B*(U^(-c)+d*U^(-e))) :
    |F*G| ≤ (3*A*B)*(U^(-(a+c))+d*U^(-(b+e))) := by
  have h1 : U^(-a)*U^(-c) = U^(-(a+c)) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have h2 : U^(-a)*U^(-e) ≤ U^(-(b+e)) := by
    rw [← Real.rpow_add hU]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have h3 : U^(-b)*U^(-c) ≤ U^(-(b+e)) := by
    rw [← Real.rpow_add hU]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have h4 : U^(-b)*U^(-e) = U^(-(b+e)) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have hd2 : d^2 ≤ d := by nlinarith
  have hp : 0 ≤ U^(-(a+c)) := by positivity
  have hq : 0 ≤ U^(-(b+e)) := by positivity
  have hexpand :
      (U^(-a)+d*U^(-b))*(U^(-c)+d*U^(-e)) ≤
        3*(U^(-(a+c))+d*U^(-(b+e))) := by
    calc
      _ = U^(-(a+c))+d*(U^(-a)*U^(-e))+d*(U^(-b)*U^(-c))+
          d^2*U^(-(b+e)) := by rw [← h1, ← h4]; ring
      _ ≤ U^(-(a+c))+d*U^(-(b+e))+d*U^(-(b+e))+d*U^(-(b+e)) := by
        gcongr
      _ ≤ _ := by nlinarith
  calc
    |F*G| = |F| * |G| := abs_mul _ _
    _ ≤ (A*(U^(-a)+d*U^(-b)))*(B*(U^(-c)+d*U^(-e))) :=
      mul_le_mul hF hG (abs_nonneg _) (by positivity)
    _ = (A*B)*((U^(-a)+d*U^(-b))*(U^(-c)+d*U^(-e))) := by ring
    _ ≤ (A*B)*(3*(U^(-(a+c))+d*U^(-(b+e)))) :=
      mul_le_mul_of_nonneg_left hexpand (by positivity)
    _ = _ := by ring

/-- Graph node RIIE2-M (review C4): a single homogeneous factor can be
used as a two-weight majorant without any decomposition of the function. -/
theorem two_weight_single {U d C F a : ℝ}
    (hU : 0 < U) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hF : |F| ≤ C*U^(-a)) : |F| ≤ C*(U^(-a)+d*U^(-a)) := by
  exact hF.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hd (Real.rpow_nonneg hU.le _))) hC)

/-- Graph node RIIE2-M (review C4): all remainder exponents below twenty
can be weakened to twenty after the exact monomial product is estimated. -/
theorem two_weight_weaken {U d C F a b : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hb : b ≤ 20) (hF : |F| ≤ C*(U^(-a)+d*U^(-b))) :
    |F| ≤ C*(U^(-a)+d*U^(-(20 : ℝ))) := by
  exact hF.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith : -(20 : ℝ) ≤ -b)) hd)) hC)

/-- Graph node RIIE2-M (review C4): absolute values of a finite
polynomial sum add their nonnegative comparison coefficients. -/
theorem two_weight_add {U d A B F G a : ℝ}
    (hF : |F| ≤ A*(U^(-a)+d*U^(-(20 : ℝ))))
    (hG : |G| ≤ B*(U^(-a)+d*U^(-(20 : ℝ)))) :
    |F+G| ≤ (A+B)*(U^(-a)+d*U^(-(20 : ℝ))) := by
  exact (abs_add_le _ _).trans (by nlinarith only [hF,hG])

/-- Graph node RIIE2-M (review C4): constants multiplying a monomial
remain explicit in its comparison coefficient. -/
theorem two_weight_scale {U d A F a b : ℝ} (c : ℝ)
    (hF : |F| ≤ A*(U^(-a)+d*U^(-b))) :
    |c*F| ≤ (|c| * A)*(U^(-a)+d*U^(-b)) := by
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left hF (abs_nonneg c)
  convert h using 1 <;> ring

end CriticalCollapse.RiiEps
