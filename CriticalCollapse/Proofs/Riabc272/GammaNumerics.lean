module

public import CriticalCollapse.Proofs.Riabc272.Constants

@[expose] public section
namespace CriticalCollapse.Riabc272

/-- Graph node RIA-BC, scalar flux absorption:
the preliminary small power converts the energy contribution into 2 C_E
rather than the source's allowed 5 C_E. -/
theorem riaBc_gamma_energy_absorb {U E B γ δ : ℝ} (hU : 0 < U) (hB : 0 ≤ B)
    (hE : E ≤ B*U^(1+2*δ)) (hpow : U^(2+2*δ) ≤ (1/16)*U^γ) :
    32*(U*E) ≤ 2*B*U^γ := by
  have hEU : U*E ≤ B*U^(2+2*δ) := by
    have hh := mul_le_mul_of_nonneg_left hE hU.le
    have hid : U*(B*U^(1+2*δ)) = B*U^(2+2*δ) := by
      calc
        _ = B*(U^(1:ℝ)*U^(1+2*δ)) := by rw [Real.rpow_one]; ring
        _ = B*U^(1+(1+2*δ)) := by rw [← Real.rpow_add hU]
        _ = _ := by congr 1; congr 1; ring
    exact hh.trans_eq hid
  nlinarith only [hEU,mul_le_mul_of_nonneg_left hpow hB]

/-- Graph node RIA-BC, Schwarz absorption:
the quantitative (c6) margin and logarithmic weight absorb the full scalar
Schwarz term into the prescribed 8 sqrt(C_E) L'_K coefficient. -/
theorem riaBc_gamma_schwarz_absorb {U V E B L γ δ b : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hE : E ≤ B*U^(1+2*δ)) (hδ : U^δ ≤ 1/128)
    (hlogW : U^b*Real.sqrt (Real.log (U/V)) ≤ 2*L) (hγb : γ+b = 1) :
    32*(U*Real.sqrt ((Real.log (U/V)/U)*E)) ≤ 8*Real.sqrt B*L*U^γ := by
  have hlog : 0 ≤ Real.log (U/V) := Real.log_nonneg ((one_le_div hV).2 hVU)
  have hQ : Real.sqrt ((Real.log (U/V)/U)*E) ≤ Real.sqrt B*U^δ*Real.sqrt (Real.log (U/V)) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity,?_⟩
    have hh := mul_le_mul_of_nonneg_left hE (div_nonneg hlog hU.le)
    have hid : (Real.log (U/V)/U)*(B*U^(1+2*δ)) = B*U^(2*δ)*Real.log (U/V) := by
      rw [Real.rpow_add hU,Real.rpow_one]
      field_simp
    rw [hid] at hh
    have hpow : (U^δ)^2 = U^(2*δ) := by
      rw [← Real.rpow_mul_natCast hU.le]
      congr 1
      norm_num [mul_comm]
    rw [mul_pow,mul_pow,Real.sq_sqrt hB,Real.sq_sqrt hlog,hpow]
    exact hh
  have hid : U*(Real.sqrt B*U^δ*Real.sqrt (Real.log (U/V))) =
      (Real.sqrt B*U^γ*U^δ)*(U^b*Real.sqrt (Real.log (U/V))) := by
    have he : U^γ*U^b = U := by rw [← Real.rpow_add hU,hγb,Real.rpow_one]
    rw [show (Real.sqrt B*U^γ*U^δ)*(U^b*Real.sqrt (Real.log (U/V))) =
      U^γ*U^b*(Real.sqrt B*U^δ*Real.sqrt (Real.log (U/V))) by ring,he]
  have hq1 := mul_le_mul_of_nonneg_left hQ hU.le
  rw [hid] at hq1
  have hq2 := mul_le_mul_of_nonneg_left hlogW (show 0 ≤ Real.sqrt B*U^γ*U^δ by positivity)
  have hq3 := mul_le_mul_of_nonneg_right hδ (show 0 ≤ 2*Real.sqrt B*U^γ*L by positivity)
  nlinarith only [hq1,hq2,hq3,mul_nonneg (Real.sqrt_nonneg B) (mul_nonneg hL (Real.rpow_nonneg hU.le γ))]

end CriticalCollapse.Riabc272
