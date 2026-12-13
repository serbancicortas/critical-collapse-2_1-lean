module

public import CriticalCollapse.Proofs.RrChainB.DeltaSystem

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull RiEps RrChainB

/-- Graph node RR-63-DB (RR-63D-64C1 §1.4).
The three first-difference forcing terms are bounded in the weight
r times X to the c²+theta. This estimate uses the uncommuted radius
differences and background scalar jets. -/
theorem rr63Db_firstForcingMajorant {r u v d K B eps dr dru drv a b m : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) (hvu : v ≤ u) (hru : r ≤ u)
    (hd : 1/2 ≤ d) (heps : 0 ≤ eps) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hrD : |dr| ≤ K*eps*r^2*u) (huD : |dru| ≤ K*eps*r*u)
    (hvD : |drv| ≤ K*eps*r^2*(u/v)^d)
    (ha : |a| ≤ B/u) (hb : |b| ≤ B/v*(u/v)^(-(1:ℝ)/2))
    (hm : |m| ≤ B/r/v*(u/v)^(-(1:ℝ)/2)) :
    |-(2*dr*m+dru*b+drv*a)| ≤ 4*K*B*eps*r*(u/v)^d := by
  let X := u/v
  have hX0 : 0 < X := div_pos hu hv
  have hX : 1 ≤ X := (one_le_div hv).2 hvu
  have hy : X^((1:ℝ)/2) ≤ X^d := Real.rpow_le_rpow_of_exponent_le hX hd
  have hpow : X*X^(-(1:ℝ)/2) = X^((1:ℝ)/2) := by
    nth_rw 1 [← Real.rpow_one X]
    rw [← Real.rpow_add hX0]
    norm_num
  have h₁ : |2*dr*m| ≤ 2*K*B*eps*r*X^d := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ (2*(K*eps*r^2*u))*(B/r/v*X^(-(1:ℝ)/2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrD (by norm_num)) hm (abs_nonneg _) (by positivity)
      _ = 2*K*B*eps*r*(X*X^(-(1:ℝ)/2)) := by dsimp [X]; field_simp
      _ ≤ _ := by rw [hpow]; gcongr
  have h₂ : |dru*b| ≤ K*B*eps*r*X^d := by
    rw [abs_mul]
    calc
      _ ≤ (K*eps*r*u)*(B/v*X^(-(1:ℝ)/2)) :=
        mul_le_mul huD hb (abs_nonneg _) (by positivity)
      _ = K*B*eps*r*(X*X^(-(1:ℝ)/2)) := by dsimp [X]; ring
      _ ≤ _ := by rw [hpow]; gcongr
  have h₃ : |drv*a| ≤ K*B*eps*r*X^d := by
    rw [abs_mul]
    calc
      _ ≤ (K*eps*r^2*X^d)*(B/u) := mul_le_mul hvD ha (abs_nonneg _) (by positivity)
      _ = K*B*eps*r*X^d*(r/u) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hu).2 hru)
  rw [abs_neg]
  exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
    ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by change _ = 4*K*B*eps*r*X^d; ring))

end CriticalCollapse.Prio7
