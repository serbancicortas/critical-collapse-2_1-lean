module

public import CriticalCollapse.Proofs.Rij276.C0

@[expose] public section
namespace CriticalCollapse.Rij276

/-- Graph node RR-63A-C1, clause 6.3 majorant (RR-63A-CLOSE
L208–214): the exact three terms of the weighted wave equation have
bound 2 C_0 sqrt(r) X + sqrt(C_E)(|Lambda|+1) H/sqrt(r).
The source threshold r² X<=1/64 permits the harmless larger preliminary
lapse bound Omega²<=3X. -/
theorem rr63aC1_weighted_bound_algebra {R S C E H X Ω Λ F f ru rv w : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hSq : S^2 = R)
    (_hC : 0 ≤ C) (hE : 0 ≤ E) (hH : 0 ≤ H) (_hX : 0 ≤ X)
    (hΩ : 0 ≤ Ω) (hΩb : Ω ≤ 3*X) (hsmall : R^2*X ≤ 1/64)
    (hF : |F| ≤ 4*C*R*X) (hf : |f| ≤ 2*E*R*H)
    (hru : |ru| ≤ 3/4) (hrv : |rv| ≤ 3/4)
    (hw : w = F/(2*S)+(Λ/4)*f*S*Ω-f*ru*rv/(4*R*S)) :
    |w| ≤ 2*C*S*X+E*(|Λ|+1)*H/S := by
  have h1 : |F/(2*S)| ≤ 2*C*S*X := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*S)]
    apply (div_le_iff₀ (by positivity : 0 < 2*S)).2
    calc
      _ ≤ 4*C*R*X := hF
      _ = (2*C*S*X)*(2*S) := by rw [← hSq]; ring
  have h2 : |(Λ/4)*f*S*Ω| ≤ E*|Λ| *H/(2*S) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*S)).2
    calc
      _ = (|Λ|/4)*|f| *S*Ω*(2*S) := by
        rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),
          abs_of_pos hS,abs_of_nonneg hΩ]
      _ ≤ (|Λ|/4)*(2*E*R*H)*S*(3*X)*(2*S) := by gcongr
      _ = (3*E*|Λ| *H)*(R^2*X) := by rw [← hSq]; ring
      _ ≤ (3*E*|Λ| *H)*(1/64) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ E*|Λ| *H := by nlinarith only [mul_nonneg (mul_nonneg hE (abs_nonneg Λ)) hH]
  have hprod : |ru| *|rv| ≤ (9:ℝ)/16 := by
    have hh := mul_le_mul hru hrv (abs_nonneg rv) (by norm_num : (0:ℝ) ≤ 3/4)
    norm_num at hh
    exact hh
  have h3 : |f*ru*rv/(4*R*S)| ≤ E*H/(2*S) := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*R*S)]
    apply (div_le_iff₀ (by positivity : 0 < 4*R*S)).2
    calc
      _ = |f| *(|ru| *|rv|) := by ring
      _ ≤ (2*E*R*H)*((9:ℝ)/16) := mul_le_mul hf hprod (by positivity) (by positivity)
      _ ≤ 2*E*R*H := by nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hE) hR.le) hH]
      _ = (E*H/(2*S))*(4*R*S) := by field_simp; ring
  have hsum := abs_sub ((F/(2*S))+(Λ/4)*f*S*Ω) (f*ru*rv/(4*R*S))
  have hadd := abs_add_le (F/(2*S)) ((Λ/4)*f*S*Ω)
  rw [← hw] at hsum
  have hEH : 0 ≤ E*(|Λ|+1)*H/S := by positivity
  have heq : E*|Λ| *H/(2*S)+E*H/(2*S) = (E*(|Λ|+1)*H/S)/2 := by ring
  nlinarith only [hsum,hadd,h1,h2,h3,hEH,heq]

end CriticalCollapse.Rij276
