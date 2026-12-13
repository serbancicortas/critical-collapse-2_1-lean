module

public import CriticalCollapse.Proofs.LocRi191.RegionGeometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace CriticalCollapse.Ri211
open Set Filter Topology

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1138):
the lower Region I boundary converts its logarithmic ratio into a multiple
of |log |u||. K is fixed before the point and the initial time. -/
theorem improveA2_log_ratio {K U V d : ℝ} (hK : 0 < K) (hU : 0 < U) (hV : 0 < V)
    (hd : d ≤ 1) (hsmall : U ≤ Real.exp (-1)) (hbound : K*U^(d+2) ≤ V) :
    Real.log (U/V) ≤ (|Real.log K|+2)*|Real.log U| := by
  have hlogU : Real.log U ≤ -1 := by
    have hh := Real.log_le_log hU hsmall
    rw [Real.log_exp] at hh
    exact hh
  have hlogB := Real.log_le_log (mul_pos hK (Real.rpow_pos_of_pos hU _)) hbound
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hU _).ne',Real.log_rpow hU] at hlogB
  rw [Real.log_div hU.ne' hV.ne',abs_of_nonpos (by linarith : Real.log U ≤ 0)]
  have hlogK := neg_abs_le (Real.log K)
  have hm := mul_nonneg (show 0 ≤ 1-d by linarith) (show 0 ≤ -Real.log U by linarith)
  have hscale := mul_le_mul_of_nonneg_left (show 1 ≤ -Real.log U by linarith) (abs_nonneg (Real.log K))
  nlinarith only [hlogB,hlogK,hm,hscale]

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1139–1141):
the logarithmic remainder is smaller than the required bootstrap power.
The numerical constant and exponent are fixed before the cutoff. -/
theorem improveA2_log_small (C β : ℝ) (hC : 0 ≤ C) (hβ : β < 1) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), C*x*Real.sqrt |Real.log x| ≤ (1/4)*x^β := by
  have he : 0 < 1/(4*(C+1)) := by positivity
  have ho := isLittleO_abs_log_rpow_rpow_nhdsGT_zero (1/2) (show β-1 < 0 by linarith)
  have hb := ho.bound he
  filter_upwards [hb,eventually_mem_nhdsWithin] with x hx hx0
  have hxpos : 0 < x := hx0
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg hxpos.le _),← Real.sqrt_eq_rpow] at hx
  have hm := mul_le_mul_of_nonneg_left hx (mul_nonneg hC hxpos.le)
  have heq : x*x^(β-1) = x^β := by
    calc
      x*x^(β-1) = x^(1:ℝ)*x^(β-1) := by rw [Real.rpow_one]
      _ = x^β := by rw [← Real.rpow_add hxpos]; congr 1; ring
  have hcoeff : C*(1/(4*(C+1))) ≤ 1/4 := by
    rw [mul_one_div]
    apply (div_le_iff₀ (show 0 < 4*(C+1) by positivity)).2
    linarith
  have hc := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hxpos.le β)
  have hm' : C*x*Real.sqrt |Real.log x| ≤ (C*(1/(4*(C+1))))*(x*x^(β-1)) := by
    nlinarith only [hm]
  rw [heq] at hm'
  exact hm'.trans hc

end CriticalCollapse.Ri211
