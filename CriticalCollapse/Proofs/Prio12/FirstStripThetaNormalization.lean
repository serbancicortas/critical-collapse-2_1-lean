module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Prio12

/-- RR-64-A (A3), weighted scalar datum after division by the outgoing
radius derivative. Here the normalized radius is r/U and the normalized
scalar derivative is √(UY) ∂ᵥφ. The estimate uses the common error size
for the radius, its derivative and the scalar. -/
theorem rr64A_normalizedThetaEstimate {R ν P c e C : ℝ}
    (he : e ∈ Set.Icc (0 : ℝ) 1) (hC : 0 ≤ C) (hc : |c| ≤ 1)
    (hν : (1 : ℝ)/4 ≤ ν)
    (hR : |R-1/2| ≤ C*e) (hV : |ν-1/2| ≤ C*e) (hP : |P-c| ≤ C*e) :
    |R*P^2/ν-c^2| ≤ (8*C*(1+C)^2+C*(2+C))*e := by
  have hν0 : 0 < ν := by linarith
  have hDiff : |R-ν| ≤ 2*C*e := by
    rw [show R-ν = (R-1/2)-(ν-1/2) by ring]
    calc
      _ ≤ |R-1/2|+|ν-1/2| := abs_sub _ _
      _ ≤ C*e+C*e := add_le_add hR hV
      _ = _ := by ring
  have hp : |P| ≤ 1+C := by
    rw [show P = (P-c)+c by ring]
    calc
      _ ≤ |P-c|+|c| := abs_add_le _ _
      _ ≤ C*e+1 := add_le_add hP hc
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left he.2 hC]
  have hsum : |P+c| ≤ 2+C := (abs_add_le _ _).trans (by linarith only [hp,hc])
  have hsq : |P^2| ≤ (1+C)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hp _
  have hratio : |(R-ν)/ν| ≤ 8*C*e := by
    rw [abs_div,abs_of_pos hν0]
    apply (div_le_iff₀ hν0).2
    exact hDiff.trans (by
      have hmul := mul_le_mul_of_nonneg_left hν (show 0 ≤ 8*C*e by positivity [he.1])
      linarith only [hmul])
  rw [show R*P^2/ν-c^2 = ((R-ν)/ν)*P^2+(P-c)*(P+c) by field_simp; ring]
  calc
    _ ≤ |((R-ν)/ν)*P^2|+|(P-c)*(P+c)| := abs_add_le _ _
    _ ≤ (8*C*e)*(1+C)^2+(C*e)*(2+C) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hratio hsq (abs_nonneg _) (by positivity [he.1]))
        (mul_le_mul hP hsum (abs_nonneg _) (mul_nonneg hC he.1))
    _ = _ := by ring

end CriticalCollapse.Prio12
