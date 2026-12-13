module

public import CriticalCollapse.Proofs.Riabc272.LogWeight
public import CriticalCollapse.Proofs.Ria279.ClippedGammaFluxSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Ri211 Riabc272

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L150):
the actual A1 outgoing flux with exponent delta, rather than the improved
energy exponent, suffices for the gamma bulk bound after the source
boundary-power and logarithmic estimates. -/
theorem r63b3srcClipped_gammaAbsorb8 {d K U V E C δ : ℝ}
    (hd : 3/4 ≤ d) (hd1 : d < 1) (hK : 0 < K) (hU : 0 < U) (hV : 0 < V)
    (hU1 : U ≤ 1) (hVU : V ≤ U) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hbound : K*U^(d+2) ≤ V) (hE : E ≤ U*U^δ) :
    32*((C/d)*U^2*(U/V)^d+U*E+U*Real.sqrt ((Real.log (U/V)/U)*E)) ≤
      32*((C/d)*K^(-d)+1+2*gammaLogConstant K)*U^(2-d*(d+1)) := by
  have hEU : E ≤ U := hE.trans (by
    have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_one hU.le hU1 hδ) hU.le
    simpa only [mul_one] using hh)
  have hpoint : (-U,-V) ∈ regionK d K (-U) := by
    refine ⟨le_rfl,by linarith,neg_le_neg hVU,?_⟩
    simpa only [abs_neg,abs_of_pos hU] using neg_le_neg hbound
  have hgeo := riaEs_region_weight (by linarith : 0 ≤ d) hK hpoint
  simp only [abs_neg,abs_of_pos hU,abs_of_pos hV,epsilonK] at hgeo
  have hgeom := mul_le_mul_of_nonneg_left hgeo (show 0 ≤ C/d by positivity)
  have hγ : 0 ≤ 2-d*(d+1) := by nlinarith [mul_pos (by linarith : 0 < 1-d) (by linarith : 0 < d+2)]
  have hγ2 : 2-d*(d+1) ≤ 2 := by nlinarith
  have hU2 : U^2 ≤ U^(2-d*(d+1)) := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hU hU1 hγ2
  have henergy : U*E ≤ U^(2-d*(d+1)) :=
    (mul_le_mul_of_nonneg_left hEU hU.le).trans (by nlinarith only [hU2])
  have hlog : 0 ≤ Real.log (U/V) := Real.log_nonneg ((one_le_div hV).2 hVU)
  have hsch : Real.sqrt ((Real.log (U/V)/U)*E) ≤ Real.sqrt (Real.log (U/V)) := by
    apply Real.sqrt_le_sqrt
    have hh := mul_le_mul_of_nonneg_left hEU (div_nonneg hlog hU.le)
    simpa only [div_mul_cancel₀ _ hU.ne'] using hh
  have hlogW := riaBc_log_weight hd hd1 hK hU hV hU1 hVU hbound
  have hid : U = U^(2-d*(d+1))*U^(d*(d+1)-1) := by
    rw [← Real.rpow_add hU,show (2-d*(d+1))+(d*(d+1)-1) = 1 by ring,Real.rpow_one]
  have hlogB : U*Real.sqrt (Real.log (U/V)) ≤ 2*gammaLogConstant K*U^(2-d*(d+1)) := by
    calc
      _ = U^(2-d*(d+1))*(U^(d*(d+1)-1)*Real.sqrt (Real.log (U/V))) := by rw [← mul_assoc,← hid]
      _ ≤ U^(2-d*(d+1))*(2*gammaLogConstant K) := mul_le_mul_of_nonneg_left hlogW (Real.rpow_nonneg hU.le _)
      _ = _ := by ring
  have hschB := (mul_le_mul_of_nonneg_left hsch hU.le).trans hlogB
  nlinarith only [hgeom,henergy,hschB]

end CriticalCollapse.Ria279
