module

public import CriticalCollapse.Proofs.RiEps.ScalarTransport

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.3): the three products of G2
have the U3 weight. The r U X^s gain is retained in the two radius terms.
This algebraic helper is separate from the predecessor instantiations. -/
theorem scalarWave_secondU_source_bound_audited
    {q ruu ruv pu pv puv B U X R : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hX : 1 ≤ X)
    (hq : |q| ≤ B) (hruu : |ruu| ≤ B*R) (hruv : |ruv| ≤ B*R)
    (hpu : |pu| ≤ B/U) (hpv : |pv| ≤ B/U*X^(1/2 : ℝ))
    (hpuv : |puv| ≤ B/U^2*X^(1/2 : ℝ))
    (hscale : R*U ≤ B) :
    |-3*q*puv-ruu*pv-ruv*pu| ≤
      (3*B^2+2*B^3)/U^2*X^(1/2 : ℝ) := by
  have hroot : 1 ≤ X^(1/2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hRbound : R ≤ B/U := (le_div_iff₀ hU).2 hscale
  have hruu2 := hruu.trans (mul_le_mul_of_nonneg_left hRbound hB)
  have hruv2 := hruv.trans (mul_le_mul_of_nonneg_left hRbound hB)
  have hpU : |pu| ≤ B/U*X^(1/2 : ℝ) :=
    hpu.trans (le_mul_of_one_le_right (by positivity) hroot)
  calc
    _ ≤ 3*|q| *|puv|+|ruu| *|pv|+|ruv| *|pu| := by
      have h1 := abs_sub (-3*q*puv) (ruu*pv)
      have h2 := abs_sub (-3*q*puv-ruu*pv) (ruv*pu)
      simp only [abs_mul,abs_neg,show |(3 : ℝ)| = 3 by norm_num] at h1 h2
      linarith only [h1,h2]
    _ ≤ 3*B*(B/U^2*X^(1/2 : ℝ))+
        (B*(B/U))*(B/U*X^(1/2 : ℝ))+(B*(B/U))*(B/U*X^(1/2 : ℝ)) := by gcongr
    _ = _ := by field_simp; ring

end CriticalCollapse.RiEps
