module

public import CriticalCollapse.Proofs.Ria279.Weights

@[expose] public section
namespace CriticalCollapse.Ria279

/-- R63B-3-SRC-CLIPPED L157: the logarithmic Schwarz factor retains
the source radius and power weights before any logarithm absorption. -/
theorem r63b3srcClipped_logWeight7 {U R L δ gap : ℝ}
    (hU : 0 < U) (hR : 0 ≤ R) (hRU : R ≤ U) (hgap : gap ≤ 4*R) :
    Real.sqrt (R*U^δ)*(gap*Real.sqrt (U*L)) ≤
      4*R*U^(1+δ/2)*Real.sqrt L := by
  have hsRU : Real.sqrt R*Real.sqrt U ≤ U := by
    have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRU) (Real.sqrt_nonneg U)
    simpa only [Real.mul_self_sqrt hU.le] using hh
  have he : Real.sqrt (R*U^δ) = Real.sqrt R*U^(δ/2) := by
    rw [Real.sqrt_mul hR,Real.sqrt_eq_rpow (U^δ),← Real.rpow_mul hU.le]
    congr 1
    ring
  rw [he,Real.sqrt_mul hU.le]
  have h₁ := mul_le_mul_of_nonneg_right hgap
    (show 0 ≤ Real.sqrt R*U^(δ/2)*Real.sqrt U*Real.sqrt L by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hsRU
    (show 0 ≤ 4*R*U^(δ/2)*Real.sqrt L by positivity)
  have hex : U^(1+δ/2) = U*U^(δ/2) := by rw [Real.rpow_add hU,Real.rpow_one]
  rw [hex]
  nlinarith only [h₁,h₂]

end CriticalCollapse.Ria279
