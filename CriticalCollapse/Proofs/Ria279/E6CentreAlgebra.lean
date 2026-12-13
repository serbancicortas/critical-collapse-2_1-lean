module

public import CriticalCollapse.Proofs.Ria279.WeightedHigherCentre
public import CriticalCollapse.Proofs.Ria279.WeightedSecondFormula

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull Rij276

/-- Graph node C2PHI-MAIN, E6 at Gamma (C2PHI-I L376–399):
the second product expression has an r^(3/2) majorant from the scalar
cubic, quadratic and linear vanishing estimates. -/
theorem c2phiMain_secondWeighted_bound {S A B f a aa rv rvv : ℝ}
    (hS : 0 < S) (hA : 0 ≤ A) (hB : 0 ≤ B) (hSB : S^2 ≤ B)
    (hf : |f| ≤ A*S^6) (ha : |a| ≤ A*S^4) (haa : |aa| ≤ A*S^2)
    (hrv : |rv| ≤ B) (hrvv : |rvv| ≤ B) :
    |S*aa+(rv*a+rv*a)/(2*S)+f*(rvv/(2*S)-rv*rv/(4*S^3))| ≤
      (A+B*A+B^2*A)*S^3 := by
  have hSn : S ≠ 0 := hS.ne'
  have h1 : |S*aa| ≤ A*S^3 := by
    rw [abs_mul,abs_of_pos hS]
    nlinarith only [mul_le_mul_of_nonneg_left haa hS.le]
  have h2 : |rv*a/S| ≤ B*A*S^3 := by
    rw [abs_div,abs_mul,abs_of_pos hS]
    calc
      _ ≤ B*(A*S^4)/S := by gcongr
      _ = _ := by field_simp
  have h3 : |f*rvv/(2*S)| ≤ B^2*A*S^3/2 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*S)]
    calc
      _ ≤ (A*S^6)*B/(2*S) := by gcongr
      _ = (B*A*S^3/2)*S^2 := by field_simp
      _ ≤ (B*A*S^3/2)*B := mul_le_mul_of_nonneg_left hSB (by positivity)
      _ = _ := by ring
  have h4 : |f*rv*rv/(4*S^3)| ≤ B^2*A*S^3/4 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 4*S^3)]
    calc
      _ ≤ (A*S^6)*B*B/(4*S^3) := by gcongr
      _ = _ := by field_simp
  have ee : S*aa+(rv*a+rv*a)/(2*S)+f*(rvv/(2*S)-rv*rv/(4*S^3)) =
      S*aa+rv*a/S+f*rvv/(2*S)-f*rv*rv/(4*S^3) := by ring
  rw [ee]
  have hh := abs_sub (S*aa+rv*a/S+f*rvv/(2*S)) (f*rv*rv/(4*S^3))
  have hh2 := abs_add_le (S*aa+rv*a/S) (f*rvv/(2*S))
  have hh3 := abs_add_le (S*aa) (rv*a/S)
  have hp : 0 ≤ B^2*A*S^3 := by positivity
  nlinarith only [hh,hh2,hh3,h1,h2,h3,h4,hp]

end CriticalCollapse.Ria279
