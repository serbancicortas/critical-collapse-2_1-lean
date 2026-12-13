module

public import CriticalCollapse.Proofs.Riabc272.LogWeight
public import CriticalCollapse.Proofs.Riabc272.Threshold
public import CriticalCollapse.Proofs.Riabc272.GammaNumerics

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Ri211

/-- Graph node RIA-BC, gamma remainder absorption: the sharpened gamma flux is bounded by the exact source C_gamma
using the Region I boundary and the already prescribed (c2),(c6) margins. -/
theorem riaBc_gamma_remainder {Λ d K U V E : ℝ} (hΛ : Λ < 0)
    (hd : 3/4 ≤ d) (hd1 : d < 1) (hK : 0 < K) (hU : 0 < U) (hV : 0 < V)
    (hVU : V ≤ U) (hbound : K*U^(d+2) ≤ V)
    (hcut : U ≤ bootstrapThreshold Λ d K)
    (hE : E ≤ energyConstant Λ d K*U^(1+2*((1-d)*(3+2*d)/2))) :
    32*((radiusConstant Λ d/d)*U^2*(U/V)^d+U*E+
      U*Real.sqrt ((Real.log (U/V)/U)*E)) ≤ gammaConstant Λ d K*U^(2-d*(d+1)) := by
  let C := radiusConstant Λ d
  let B := energyConstant Λ d K
  let L := gammaLogConstant K
  let γ := 2-d*(d+1)
  let β := γ/2
  let δ := (1-d)*(3+2*d)/2
  let b := d*(d+1)-1
  have hcond := riaBc_threshold_conditions hΛ hd hd1 hK hU.le hcut
  have hU1 : U ≤ 1 := hcond.1.trans (min_le_left _ _)
  have hβ1 : β ≤ 1 := by dsimp [β,γ]; nlinarith
  have hquarter : U ≤ 1/4 := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hU hU1 hβ1
    rw [Real.rpow_one] at hh
    exact hh.trans hcond.2.1
  have hB64 : 64 ≤ B := riaBc_energyConstant_lower Λ d K hK
  have hB : 0 < B := by linarith
  have hC : 0 ≤ C := by dsimp [C,radiusConstant]; positivity
  have hδsmall : U^δ ≤ 1/128 := by
    have hh : B*U^δ ≤ 1/2 := hcond.2.2.2.2.2.1
    nlinarith [mul_nonneg (by linarith : 0 ≤ B-64) (Real.rpow_nonneg hU.le δ)]
  have hγ0 : 0 ≤ U^γ := Real.rpow_nonneg hU.le _
  have hL : 0 ≤ L := by dsimp [L,gammaLogConstant]; positivity
  have hpoint : (-U,-V) ∈ regionK d K (-U) := by
    refine ⟨le_rfl,by linarith,neg_le_neg hVU,?_⟩
    simpa only [abs_neg,abs_of_pos hU] using neg_le_neg hbound
  have hgeo := riaEs_region_weight (by linarith : 0 ≤ d) hK hpoint
  simp only [abs_neg,abs_of_pos hU,abs_of_pos hV,epsilonK] at hgeo
  have h32d : 32/d ≤ 54 := (div_le_iff₀ (by linarith : 0 < d)).2 (by linarith)
  have hgeom : 32*((C/d)*U^2*(U/V)^d) ≤ 54*C*K^(-d)*U^γ := by
    have h1 := mul_le_mul_of_nonneg_left hgeo (show 0 ≤ 32*C/d by positivity)
    have h2 := mul_le_mul_of_nonneg_right h32d (show 0 ≤ C*(K^(-d)*U^γ) by positivity)
    dsimp only [γ] at h2 ⊢
    calc
      _ = (32*C/d)*(U^2*(U/V)^d) := by ring
      _ ≤ (32*C/d)*(K^(-d)*U^(2-d*(d+1))) := h1
      _ = (32/d)*(C*(K^(-d)*U^(2-d*(d+1)))) := by ring
      _ ≤ 54*(C*(K^(-d)*U^(2-d*(d+1)))) := h2
      _ = _ := by ring
  have hpowId : 2+2*δ = γ+(3-d^2) := by dsimp [δ,γ]; ring
  have hlarge : 2 ≤ 3-d^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-d) (by linarith : 0 ≤ 1+d)]
  have hpowSmall : U^(2+2*δ) ≤ (1/16)*U^γ := by
    rw [hpowId,Real.rpow_add hU]
    have hh : U^(3-d^2) ≤ U^2 := by
      convert Real.rpow_le_rpow_of_exponent_ge hU hU1 hlarge using 1
      norm_num
    have hU2 : U^2 ≤ 1/16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (hh.trans hU2) hγ0]
  have henergy := riaBc_gamma_energy_absorb hU hB.le hE hpowSmall
  have hlogW : U^b*Real.sqrt (Real.log (U/V)) ≤ 2*L :=
    riaBc_log_weight hd hd1 hK hU hV hU1 hVU hbound
  have hγb : γ+b = 1 := by dsimp [γ,b]; ring
  have hsch := riaBc_gamma_schwarz_absorb hU hV hVU hB.le hL hE hδsmall hlogW hγb
  change 32*((C/d)*U^2*(U/V)^d+U*E+U*Real.sqrt ((Real.log (U/V)/U)*E)) ≤ _
  unfold gammaConstant
  change _ ≤ (54*C*K^(-d)+5*B+8*Real.sqrt B*L)*U^γ
  nlinarith only [hgeom,henergy,hsch,mul_nonneg hB.le hγ0]

end CriticalCollapse.Riabc272
