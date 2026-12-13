module

public import CriticalCollapse.Proofs.Ria279.C3RadiusIdentity

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3R, P-B21 (RI-GAPS-B L205–216):
the three background derivative ratios in the complete Ray-v subtraction
are bounded by the target geometric ratio (U/V)^2. -/
theorem ribC3r_weightComparisons {R U V G : ℝ}
    (hR : 0 ≤ R) (hU : 0 < U) (hV : 0 < V) (hRU : R ≤ U)
    (hG : 0 ≤ G) (hGV : G ≤ 1/V) (hG2 : U*V*G^2 = 1) :
    R^2*G^2 ≤ (U/V)^2 ∧ R^3*G^2/V ≤ (U/V)^2 ∧ R^2*G/V ≤ (U/V)^2 := by
  have hr2 := pow_le_pow_left₀ hR hRU 2
  have hgg := pow_le_pow_left₀ hG hGV 2
  have hRG2 : R*G^2 ≤ 1/V := by
    apply (le_div_iff₀ hV).2
    have hh := mul_le_mul_of_nonneg_right hRU (show 0 ≤ V*G^2 by positivity)
    nlinarith only [hh,hG2]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ U^2*(1/V)^2 := by gcongr
      _ = _ := by ring
  · calc
      _ = (R^2/V)*(R*G^2) := by ring
      _ ≤ (U^2/V)*(1/V) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ U^2*(1/V)/V := by gcongr
      _ = _ := by ring

end CriticalCollapse.Ria279
