module

public import CriticalCollapse.Proofs.Mgapp295.AsymptoticProduct
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology Asymptotics Elem

/-- Graph node MG-APP-MASS#constant-estimate:
the full epsilon factor has the asserted 1/16 times (1+O(epsilon)) rate.
The source error need only tend to zero, since it occurs in an exponent
of order epsilon. This retains the rate clause in addition to the bound. -/
theorem mgAppMass_factor_rate {A : ℝ} (hA : 0 < A) (e : ℝ → ℝ)
    (he : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0)) :
    (fun ε : ℝ => 16 * ((2:ℝ)^(ε*(2-ε)) *
      (A*|uEps ε|^(-2:ℝ)*(1+e ε))^(-ε*(2-ε))) - 1) =O[𝓝[>] 0] (fun ε : ℝ => ε) := by
  let B := fun ε : ℝ => (4-ε)*Real.log 2 - (2-ε)*Real.log A - (2-ε)*Real.log (1+e ε)
  let H := fun ε : ℝ => ε * B ε
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have h1e : Tendsto (fun ε : ℝ => 1+e ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add he
  have hlog : Tendsto (fun ε : ℝ => Real.log (1+e ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.log_one,Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1e
  have hB : Tendsto B (𝓝[>] 0) (𝓝 (4*Real.log 2 - 2*Real.log A)) := by
    convert (((tendsto_const_nhds.sub ht).mul_const (Real.log 2)).sub
      ((tendsto_const_nhds.sub ht).mul_const (Real.log A))).sub
        ((tendsto_const_nhds.sub ht).mul hlog) using 1 <;> simp [B]
  have hH : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ht.mul hB
  have hHO : H =O[𝓝[>] 0] (fun ε : ℝ => ε) := by
    simpa only [mul_one] using (isBigO_refl (fun ε : ℝ => ε) (𝓝[>] 0)).mul
      (hB.isBigO_one (F := ℝ))
  have hExp : (fun ε : ℝ => Real.exp (H ε)-1) =O[𝓝[>] 0] (fun ε : ℝ => ε) := by
    have hh := (Real.hasDerivAt_exp 0).isBigO_sub.comp_tendsto hH
    simp only [Real.exp_zero,sub_zero] at hh
    exact hh.trans hHO
  apply hExp.congr' _ EventuallyEq.rfl
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < 1+e ε :=
    h1e.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hpos] with ε hε heε
  have hu : 0 < |uEps ε| := by rw [abs_uEps]; positivity
  rw [Real.mul_rpow (by positivity : 0 ≤ A*|uEps ε|^(-2:ℝ)) heε.le,
    Real.mul_rpow hA.le (Real.rpow_nonneg hu.le _),← Real.rpow_mul hu.le,
    bn01_abs_rpow]
  have hpow : -((-2:ℝ)*(-ε*(2-ε))/ε) = -4+2*ε := by
    field_simp [(show 0 < ε from hε).ne']
    ring
  rw [hpow,show (-4+2*ε:ℝ) = -4 + (2*ε) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos hA,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos heε]
  simp only [H,B]
  rw [show ε*((4-ε)*Real.log 2-(2-ε)*Real.log A-(2-ε)*Real.log (1+e ε)) =
    Real.log 2*(ε*(2-ε)) + Real.log A*(-ε*(2-ε)) +
      Real.log 2*(2*ε) + Real.log (1+e ε)*(-ε*(2-ε)) by ring]
  simp only [Real.exp_add]
  ring

end CriticalCollapse.MgEndA
