module

public import CriticalCollapse.Proofs.Ri211.GammaLog

@[expose] public section
namespace CriticalCollapse.Ri211
open Set Filter Topology

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1139):
the outgoing A1 flux gives the displayed power and logarithmic remainders,
uniformly for every nonnegative bootstrap exponent delta1. -/
theorem improveA2_flux_remainder {U V δ E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hU1 : U ≤ 1) (hδ : 0 ≤ δ)
    (hE : E ≤ 4*U*U^δ) :
    U*E ≤ 4*U^(2+δ) ∧
      U*Real.sqrt ((Real.log (U/V)/U)*E) ≤ 2*U*Real.sqrt (Real.log (U/V)) := by
  have hpow : U^δ ≤ 1 := Real.rpow_le_one hU.le hU1 hδ
  have hlog : 0 ≤ Real.log (U/V) := Real.log_nonneg ((one_le_div hV).2 hVU)
  have hE' : E ≤ 4*U := hE.trans (by nlinarith only [hpow,hU])
  constructor
  · have hh := mul_le_mul_of_nonneg_left hE hU.le
    have he : U*(4*U*U^δ) = 4*U^(2+δ) := by rw [Real.rpow_add hU,Real.rpow_two]; ring
    exact hh.trans_eq he
  · have hh := mul_le_mul_of_nonneg_left hE' (div_nonneg hlog hU.le)
    have he : (Real.log (U/V)/U)*(4*U) = 4*Real.log (U/V) := by field_simp
    rw [he] at hh
    have hs := Real.sqrt_le_sqrt hh
    have heS : Real.sqrt (4*Real.log (U/V)) = 2*Real.sqrt (Real.log (U/V)) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    rw [heS] at hs
    nlinarith only [mul_le_mul_of_nonneg_left hs hU.le]

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1141):
a common initial-time cutoff improves A2 by a factor one half, with exactly
beta=(2-alpha)/2. C and beta precede the cutoff and every delta1. -/
theorem improveA2_cutoff (C β : ℝ) (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ U > 0, ∀ x ∈ Ioc (0:ℝ) U, ∀ δ : ℝ, 0 ≤ δ →
      C*(x^(2*β)+x^(2+δ)+Real.sqrt |Real.log x| *x) ≤ (1/2)*x^β := by
  obtain ⟨U₀,hU₀,hpow⟩ := LocRi191.improveA3_bootstrap_power (4*C) β (by positivity) hβ
  have hlog := improveA2_log_small C β hC hβ1
  obtain ⟨ε,hε,heps⟩ := Metric.mem_nhdsWithin_iff.mp hlog
  let U := min U₀ (min (ε/2) 1)
  have hU : 0 < U := lt_min hU₀ (lt_min (by positivity) (by norm_num))
  refine ⟨U,hU,?_⟩
  intro x hx δ hδ
  have hx1 : x ≤ 1 := hx.2.trans ((min_le_right U₀ _).trans (min_le_right _ _))
  have hxp := hpow x ⟨hx.1.le,hx.2.trans (min_le_left _ _)⟩
  have hxl : C*x*Real.sqrt |Real.log x| ≤ (1/4)*x^β := by
    apply heps
    refine ⟨?_,hx.1⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx.1]
    have hh : x ≤ ε/2 := hx.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hcomp : x^(2+δ) ≤ x^(2*β) :=
    Real.rpow_le_rpow_of_exponent_ge (y := 2+δ) (z := 2*β) hx.1 hx1 (by linarith only [hβ1,hδ])
  have hh := mul_le_mul_of_nonneg_left hcomp hC
  nlinarith only [hxp,hxl,hh]

end CriticalCollapse.Ri211
