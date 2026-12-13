module

public import CriticalCollapse.Proofs.Ria279.C3RadiusWeights

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3R, scalar groups (a),(b) (RI-GAPS-B L196–215):
all scalar terms in the differentiated Ray subtraction have the full
X*(U/V)^2 weight, including the quadratic difference term. -/
theorem ribC3r_scalarGroups {R U V G X C T P P2 CA p e a h g A F rG : ℝ}
    (hR : 0 ≤ R) (_hV : 0 < V) (hG : 0 ≤ G) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hP : 0 ≤ P) (hP2 : 0 ≤ P2) (hCA : 0 ≤ CA)
    (hw1 : R^2*G^2 ≤ (U/V)^2) (hw2 : R^3*G^2/V ≤ (U/V)^2)
    (hw3 : R^2*G/V ≤ (U/V)^2) (hsmall : R^2*X ≤ 1)
    (hp : |p| ≤ C*R^2*X) (he : |e| ≤ C*R^3*X)
    (ha : |a| ≤ P*G) (hh : |h| ≤ P2*G/V) (hg : |g| ≤ G)
    (hA : |A| ≤ T*R^2*X*G) (hF : |F| ≤ CA*R*X/V) (hrG : |rG| ≤ 2*R) :
    |p*a^2+(1/2)*A*(2*g+A)| ≤ (C*P^2+T+T^2/2)*X*(U/V)^2 ∧
    |e*a*h+rG*(A*h+g*F)| ≤ (C*P*P2+2*T*P2+2*CA)*X*(U/V)^2 := by
  have b1 : |p*a^2| ≤ C*P^2*X*(U/V)^2 := by
    rw [abs_mul,abs_pow]
    calc
      _ ≤ (C*R^2*X)*(P*G)^2 := by gcongr
      _ = (C*P^2*X)*(R^2*G^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw1 (by positivity)
  have b2 : |A*g| ≤ T*X*(U/V)^2 := by
    rw [abs_mul]
    calc
      _ ≤ (T*R^2*X*G)*G := by gcongr
      _ = (T*X)*(R^2*G^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw1 (by positivity)
  have b3 : |A^2| ≤ T^2*X*(U/V)^2 := by
    rw [abs_pow]
    calc
      _ ≤ (T*R^2*X*G)^2 := by gcongr
      _ = (T^2*X)*(R^2*X)*(R^2*G^2) := by ring
      _ ≤ (T^2*X)*1*((U/V)^2) := by gcongr
      _ = _ := by ring
  have b4 : |e*a*h| ≤ C*P*P2*X*(U/V)^2 := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (C*R^3*X)*(P*G)*(P2*G/V) := by gcongr
      _ = (C*P*P2*X)*(R^3*G^2/V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw2 (by positivity)
  have b5 : |rG*A*h| ≤ 2*T*P2*X*(U/V)^2 := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (2*R)*(T*R^2*X*G)*(P2*G/V) := by gcongr
      _ = (2*T*P2*X)*(R^3*G^2/V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw2 (by positivity)
  have b6 : |rG*g*F| ≤ 2*CA*X*(U/V)^2 := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (2*R)*G*(CA*R*X/V) := by gcongr
      _ = (2*CA*X)*(R^2*G/V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw3 (by positivity)
  constructor
  · have ee : p*a^2+(1/2)*A*(2*g+A) = p*a^2+A*g+A^2/2 := by ring
    rw [ee]
    have hs := abs_add_le (p*a^2+A*g) (A^2/2)
    have hs2 := abs_add_le (p*a^2) (A*g)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
    nlinarith only [hs,hs2,b1,b2,b3]
  · have ee : e*a*h+rG*(A*h+g*F) = e*a*h+rG*A*h+rG*g*F := by ring
    rw [ee]
    have hs := abs_add_le (e*a*h+rG*A*h) (rG*g*F)
    have hs2 := abs_add_le (e*a*h) (rG*A*h)
    nlinarith only [hs,hs2,b4,b5,b6]

end CriticalCollapse.Ria279
