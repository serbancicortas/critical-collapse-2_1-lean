module

public import CriticalCollapse.Proofs.Cext206.UniformTwo

@[expose] public section
namespace CriticalCollapse.Near256
open Ctx202 CtxSmall3 GAb1 ReadyD179

/-- Graph node CTX-NEAR: the MT1
threshold is positive in the source exponent and lower-order range. -/
theorem ctxNear_deltaM1_pos {α k : ℝ} (hα : 1/2 < α ∧ α < 1) (hk : 1 ≤ k) :
    0 < deltaM1 α k := by
  have hAB : 0 < ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2
  have hden : 0 < 1-α := by linarith only [hα.2]
  have hCA : 0 < cA α := by unfold cA; positivity
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  unfold deltaM1
  positivity

/-- Graph node CTX-NEAR: reducing the fixed
width coefficient by δM1 makes the sole MT2 threshold also enforce MT1.
The coefficient reduction depends only on the lower-order geometry. -/
theorem ctxNear_width_refinement {c d₁ d₂ ℓ : ℝ}
    (hc : 0 ≤ c) (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ ≤ 1)
    (hd₂ : 0 ≤ d₂) (hd₂1 : d₂ ≤ 1) (hw : ℓ ≤ (c*d₁)*d₂) :
    ℓ ≤ c*d₁ ∧ ℓ ≤ c*d₂ := by
  constructor
  · exact hw.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₂1 (mul_nonneg hc hd₁))
  · have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd₁1 hc) hd₂
    simpa only [mul_one] using hw.trans hh

end CriticalCollapse.Near256
