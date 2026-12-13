module

public import CriticalCollapse.Proofs.Riabc272.Constants

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set

/-- Graph node RIA-BC, threshold inversion:
each positive-power smallness condition is enforced by its explicit cutoff. -/
theorem riaBc_power_cutoff {A β x : ℝ} (hA : 0 < A) (hβ : 0 < β) (hx : 0 ≤ x)
    (hcut : x ≤ (1/A)^(1/β)) : A*x^β ≤ 1 := by
  have h := Real.rpow_le_rpow hx hcut hβ.le
  rw [one_div β,Real.rpow_inv_rpow (by positivity : 0 ≤ 1/A) hβ.ne'] at h
  have hh := (le_div_iff₀ hA).mp h
  simpa only [mul_comm] using hh

/-- Graph node RIA-BC, all seven smallness conditions: every initial magnitude below U_BC satisfies (c1)–(c7),
with exactly the constants and exponents chosen before the solution. -/
theorem riaBc_threshold_conditions {Λ d K x : ℝ} (hΛ : Λ < 0)
    (hd : 3/4 ≤ d) (hd1 : d < 1) (hK : 0 < K) (hx : 0 ≤ x)
    (hcut : x ≤ bootstrapThreshold Λ d K) :
    x ≤ min 1 ((1/2)*K^(-1/(d+1))) ∧
    x^((2-d*(d+1))/2) ≤ 1/4 ∧
    12*Real.exp 1*|Λ| *K^(-d)*x^(2-d*(d+1)) ≤ 1 ∧
    radiusConstant Λ d*K^(-d)*x^(2-d*(d+1)) ≤ 1/64 ∧
    radiusConstant Λ d*K^(-d)*x^((2-d*(d+1))/2) ≤ 1/2 ∧
    energyConstant Λ d K*x^((1-d)*(3+2*d)/2) ≤ 1/2 ∧
    gammaConstant Λ d K*x^((2-d*(d+1))/2) ≤ 1/2 := by
  have hα : 0 < 2-d*(d+1) := by
    nlinarith [mul_pos (by linarith : 0 < 1-d) (by linarith : 0 < d+2)]
  have hβ : 0 < (2-d*(d+1))/2 := by positivity
  have hδ : 0 < (1-d)*(3+2*d)/2 := by
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hΛp : 0 < |Λ| := abs_pos.mpr hΛ.ne
  obtain ⟨hr,hE,hG⟩ := riaBc_constants_positive (Λ := Λ) (d := d) hK
  have hrp : 0 < radiusConstant Λ d := by linarith
  have hKpow : 0 < K^(-d) := Real.rpow_pos_of_pos hK _
  change x ≤ min _ (min _ (min _ (min _ (min _ (min _ _))))) at hcut
  obtain ⟨h1,hrest⟩ := le_min_iff.mp hcut
  obtain ⟨h2,hrest⟩ := le_min_iff.mp hrest
  obtain ⟨h3,hrest⟩ := le_min_iff.mp hrest
  obtain ⟨h4,hrest⟩ := le_min_iff.mp hrest
  obtain ⟨h5,hrest⟩ := le_min_iff.mp hrest
  obtain ⟨h6,h7⟩ := le_min_iff.mp hrest
  have hb2 := riaBc_power_cutoff (A := 4) (by norm_num) hβ hx h2
  have hb3 := riaBc_power_cutoff (by positivity : 0 < 12*Real.exp 1*|Λ| *K^(-d)) hα hx h3
  have hb4 := riaBc_power_cutoff (by positivity : 0 < 64*radiusConstant Λ d*K^(-d)) hα hx h4
  have hb5 := riaBc_power_cutoff (by positivity : 0 < 2*radiusConstant Λ d*K^(-d)) hβ hx h5
  have hb6 := riaBc_power_cutoff (by positivity : 0 < 2*energyConstant Λ d K) hδ hx h6
  have hb7 := riaBc_power_cutoff (by positivity : 0 < 2*gammaConstant Λ d K) hβ hx h7
  refine ⟨h1,?_,hb3,?_,?_,?_,?_⟩ <;> nlinarith only [hb2,hb4,hb5,hb6,hb7]

end CriticalCollapse.Riabc272
