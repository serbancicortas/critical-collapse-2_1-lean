module

public import CriticalCollapse.Proofs.Ri211.EnergyRoot
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Ri211 LocRi191

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1165): the source delta1 is exactly the exponent used in the
landed RIA-ES proof, and it lies in (0,1). -/
theorem improveA1_exponent {c : ℝ} (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    1+alphaC c/(2*c^2)-alphaC c = (1-c^2)*(3+2*c^2)/2 ∧
      0 < 1+alphaC c/(2*c^2)-alphaC c ∧
      1+alphaC c/(2*c^2)-alphaC c < 1 := by
  have hc0 : c^2 ≠ 0 := by linarith only [hc]
  have hcne : c ≠ 0 := by
    intro h
    simp only [h,zero_pow (by decide : (2:ℕ) ≠ 0),ne_eq,not_true_eq_false] at hc0
  have he : 1+alphaC c/(2*c^2)-alphaC c = (1-c^2)*(3+2*c^2)/2 := by
    unfold alphaC
    field_simp [hcne]
    ring
  have hh := riaEs_exponent_margins hc hc1
  refine ⟨he,?_,?_⟩
  · rw [he]
    exact hh.1
  · rw [he]
    linarith only [hh.2.1]

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1157): the second cubic bound follows from the region definition,
with no dependence on the initial time or fields. -/
theorem improveA1_cubic_weight {d K U V R δ : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hK : 0 < K) (hd : 0 ≤ d)
    (hR : 0 ≤ R) (hRU : R ≤ U) (hVU : V ≤ U) (hbound : K*U^(d+2) ≤ V) :
    R^3*U^δ*(U/V)^d ≤ K^(-d)*R*U^(δ+2-d*(d+1)) := by
  have hpoint : (-U,-V) ∈ regionK d K (-U) := by
    refine ⟨le_rfl,neg_neg_of_pos hU,?_,?_⟩
    · linarith only [hVU]
    · simpa only [abs_neg,abs_of_pos hU] using neg_le_neg hbound
  have hw : U^2*(U/V)^d ≤ K^(-d)*U^(2-d*(d+1)) := by
    have hh := riaEs_region_weight hd hK hpoint
    simpa only [epsilonK,abs_neg,abs_of_pos hU,abs_of_pos hV] using hh
  have hR2 : R^2 ≤ U^2 := pow_le_pow_left₀ hR hRU 2
  have hm := mul_le_mul_of_nonneg_right hR2 (Real.rpow_nonneg (div_nonneg hU.le hV.le) d)
  have hm' := mul_le_mul_of_nonneg_left (hm.trans hw) (show 0 ≤ R*U^δ by positivity)
  have he : U^δ*U^(2-d*(d+1)) = U^(δ+2-d*(d+1)) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  calc
    _ ≤ (R*U^δ)*(K^(-d)*U^(2-d*(d+1))) := by nlinarith only [hm']
    _ = _ := by rw [← he]; ring

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1165): an initial-time threshold enforces the exact smallness used
by the landed radius-geometry lemmas. C,K,d are fixed before the threshold. -/
theorem improveA1_radius_cutoff (C K d : ℝ) (hC : 0 ≤ C) (hK : 0 < K)
    (hd : 0 ≤ d) (hd1 : d < 1) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, C*epsilonK d K uIn ≤ 1/64 := by
  have he : 0 < 2-d*(d+1) := by
    have hh := mul_pos (show 0 < 1-d by linarith) (show 0 < d+2 by positivity)
    nlinarith only [hh]
  obtain ⟨U,hU,hsmall⟩ := improveA3_small_rpow (32*C*K^(-d)) (2-d*(d+1))
    (by positivity) he
  refine ⟨U,hU,?_⟩
  intro uIn huIn
  have hh := hsmall |uIn| ⟨abs_nonneg _,by rw [abs_of_neg huIn.2]; linarith only [huIn.1]⟩
  dsimp only [epsilonK]
  nlinarith only [hh]

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1158–1164): restore the A1 flux power after Schwarz. -/
theorem improveA1_sqrt_flux {R U δ : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) :
    Real.sqrt (R*U^δ)*Real.sqrt R = R*U^(δ/2) := by
  rw [Real.sqrt_mul hR,Real.sqrt_eq_rpow (U^δ),← Real.rpow_mul hU]
  have he : δ*(1/2:ℝ) = δ/2 := by ring
  rw [he]
  have hs := Real.mul_self_sqrt hR
  calc
    _ = (Real.sqrt R*Real.sqrt R)*U^(δ/2) := by ring
    _ = _ := by rw [hs]

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1164): the logarithmic Schwarz factor has the source radius and
power weights, with a coefficient fixed by K before U,V,R. -/
theorem improveA1_log_factor {U V R K d δ gap : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hK : 0 < K) (hR : 0 ≤ R)
    (hRU : R ≤ U) (_hgap : 0 ≤ gap) (hgapR : gap ≤ 4*R)
    (hd : d ≤ 1) (hsmall : U ≤ Real.exp (-1))
    (hbound : K*U^(d+2) ≤ V) :
    Real.sqrt (R*U^δ)*(gap*Real.sqrt (U*Real.log (U/V))) ≤
      4*Real.sqrt (|Real.log K|+2)*R*U^(1+δ/2)*Real.sqrt |Real.log U| := by
  have hL : 0 ≤ |Real.log K|+2 := by positivity
  have hlog := improveA2_log_ratio hK hU hV hd hsmall hbound
  have hs := Real.sqrt_le_sqrt hlog
  rw [Real.sqrt_mul hL] at hs
  have hsRU : Real.sqrt R*Real.sqrt U ≤ U := by
    have hh := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRU) (Real.sqrt_nonneg U)
    simpa only [Real.mul_self_sqrt hU.le] using hh
  have he : Real.sqrt (R*U^δ) = Real.sqrt R*U^(δ/2) := by
    rw [Real.sqrt_mul hR,Real.sqrt_eq_rpow (U^δ),← Real.rpow_mul hU.le]
    congr 1
    ring
  rw [he,Real.sqrt_mul hU.le]
  have h₁ := mul_le_mul_of_nonneg_right hgapR
    (show 0 ≤ Real.sqrt R*U^(δ/2)*Real.sqrt U*Real.sqrt (Real.log (U/V)) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hsRU
    (show 0 ≤ 4*R*U^(δ/2)*Real.sqrt (Real.log (U/V)) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*R*U^(δ/2)*U by positivity)
  have hex : U^(1+δ/2) = U*U^(δ/2) := by rw [Real.rpow_add hU,Real.rpow_one]
  rw [hex]
  nlinarith only [h₁,h₂,h₃]

end CriticalCollapse.Ria279
