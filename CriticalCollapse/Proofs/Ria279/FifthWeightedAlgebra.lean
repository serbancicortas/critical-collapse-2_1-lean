module

public import CriticalCollapse.Proofs.Rij276.WeightedBoundAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node C2PHI-E, Step 2.4b (C2PHI-I L224–242): the exact
weighted wave equation retains r^(3/2), with the source coefficient
C_G=7*C0+8*|Lambda| *C0^2. The radius is R=S^2. -/
theorem c2phiE_weighted_algebra {R S C Z X Ω Λ F f ru rv w : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hSq : S^2 = R)
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) (_hX : 0 ≤ X)
    (hΩ : 0 ≤ Ω) (hΩb : Ω ≤ C*X) (hsmall : R^2*X ≤ 1)
    (hF : |F| ≤ 4*C*R^2*Z) (hf : |f| ≤ 32*C*R^3*Z)
    (hru : |ru| ≤ 3/4) (hrv : |rv| ≤ 3/4)
    (hw : w = F/(2*S)+(Λ/4)*f*S*Ω-f*ru*rv/(4*R*S)) :
    |w| ≤ (7*C+8*|Λ| *C^2)*R*S*Z := by
  have h1 : |F/(2*S)| ≤ 2*C*R*S*Z := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*S)]
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).2
    calc
      _ ≤ 4*C*R^2*Z := hF
      _ = _ := by rw [← hSq]; ring
  have h2 : |(Λ/4)*f*S*Ω| ≤ 8*|Λ| *C^2*R*S*Z := by
    calc
      _ = (|Λ|/4)*|f| *S*Ω := by
        rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),
          abs_of_pos hS,abs_of_nonneg hΩ]
      _ ≤ (|Λ|/4)*(32*C*R^3*Z)*S*(C*X) := by gcongr
      _ = (8*|Λ| *C^2*R*S*Z)*(R^2*X) := by ring
      _ ≤ (8*|Λ| *C^2*R*S*Z)*1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := mul_one _
  have hprod : |ru| *|rv| ≤ (9:ℝ)/16 := by
    have hh := mul_le_mul hru hrv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/4)
    norm_num at hh
    exact hh
  have h3 : |f*ru*rv/(4*R*S)| ≤ 5*C*R*S*Z := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*R*S)]
    apply (div_le_iff₀ (by positivity : 0 < 4*R*S)).2
    calc
      _ = |f| *(|ru| *|rv|) := by ring
      _ ≤ (32*C*R^3*Z)*((9:ℝ)/16) := mul_le_mul hf hprod (by positivity) (by positivity)
      _ ≤ 20*C*R^3*Z := by nlinarith only [mul_nonneg (mul_nonneg hC (pow_nonneg hR.le 3)) hZ]
      _ = _ := by rw [← hSq]; ring
  have hsum := abs_sub (F/(2*S)+(Λ/4)*f*S*Ω) (f*ru*rv/(4*R*S))
  have hadd := abs_add_le (F/(2*S)) ((Λ/4)*f*S*Ω)
  rw [← hw] at hsum
  nlinarith only [hsum,hadd,h1,h2,h3]

end CriticalCollapse.Ria279
