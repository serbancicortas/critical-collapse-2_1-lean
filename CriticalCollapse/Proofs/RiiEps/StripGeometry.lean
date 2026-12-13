module

public import CriticalCollapse.Proofs.RiiEps.ScalarClosed
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE2-M (STRIP2-Z0 and G0/S1): one cone threshold, fixed
before epsilon, turns the complete zeroth-order error bounds into the four
size premises of the Bondi assembly. The comparison constant is uniform. -/
theorem strip_bondi_sizes {n U C rv Omega2 r ru pu : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hC : 1 ≤ C)
    (hsmall : C*U ≤ (1/8 : ℝ))
    (hr : |r-U/2| ≤ C*U^(3-1/(2*n)))
    (hru : |ru+1/2| ≤ C*U^(2-1/(2*n)))
    (hg : |Omega2/rv| ≤ C*U^(-(2 : ℝ)))
    (hpu : |pu| ≤ C*U^(-(1 : ℝ))) :
    U/(8*C) ≤ r ∧ |r| ≤ (8*C)*U ∧
    |Omega2/rv| ≤ (8*C)*U^(-(2 : ℝ)) ∧
    |-2*ru| ≤ 8*C ∧ |pu| ≤ (8*C)*U^(-(1 : ℝ)) := by
  have hc : 0 < C := by linarith
  have hinv : 1/(2*n) ≤ (1 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < 2*n)).mpr
    linarith
  have hp : U^(3-1/(2*n)) ≤ U^(2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hq : U^(2-1/(2*n)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hU hU1
      (by linarith : 0 ≤ 2-1/(2*n))
  have herror : |r-U/2| ≤ U/8 := by
    calc
      _ ≤ C*U^(3-1/(2*n)) := hr
      _ ≤ C*U^2 := by
        convert mul_le_mul_of_nonneg_left hp hc.le using 1 <;> norm_num
      _ ≤ U/8 := by nlinarith [mul_le_mul_of_nonneg_right hsmall hU.le]
  have hrpos : 0 < r := by linarith [(abs_le.mp herror).1]
  have hlow : U/(8*C) ≤ U/8 := by
    apply (div_le_div_iff₀ (by positivity : 0 < 8*C) (by norm_num : (0 : ℝ) < 8)).mpr
    nlinarith
  have hbar : |ru| ≤ C+1/2 := by
    have := (abs_le.mp (hru.trans (mul_le_mul_of_nonneg_left hq hc.le)))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨by linarith [(abs_le.mp herror).1],?_,?_,?_,?_⟩
  · rw [abs_of_pos hrpos]
    nlinarith [(abs_le.mp herror).2]
  · exact hg.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 8*C) (by positivity))
  · rw [abs_mul]
    norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  · exact hpu.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 8*C) (by positivity))

/-- Graph node RIIE2-M (G0, L.2699): the weighted gamma bound implies
the pure U^-2 size used by the radial polynomial estimates. -/
theorem strip_gamma_size {n U t C g : ℝ} (hU : 0 < U) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hg : |g| ≤ C*U^(1-1/(2*n))/(U^(3-1/(2*n))+t^(2*n-1))) :
    |g| ≤ C*U^(-(2 : ℝ)) := by
  have hden : 0 < U^(3-1/(2*n)) := by positivity
  calc
    _ ≤ C*U^(1-1/(2*n))/(U^(3-1/(2*n))+t^(2*n-1)) := hg
    _ ≤ C*U^(1-1/(2*n))/U^(3-1/(2*n)) :=
      div_le_div_of_nonneg_left (by positivity) hden
        (le_add_of_nonneg_right (Real.rpow_nonneg ht _))
    _ = _ := by
      rw [mul_div_assoc,← Real.rpow_sub hU]
      congr 2
      ring

end CriticalCollapse.RiiEps
