module

public import CriticalCollapse.Proofs.Mgapp295.GammaScaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set Filter Topology

/-- Graph node MG-APP-MASS#constant-estimate, small-epsilon factor
: under the source background asymptotic
A*|u_epsilon|^(-2)*(1+error), with error tending to zero, the full
perturbative factor tends to 1/16. This proves the exact asymptotic
calculation, including the exponentially small u_epsilon scale. -/
theorem mgApp_gamma_factor_limit {A : ℝ} (hA : 0 < A) (e : ℝ → ℝ)
    (he : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun ε : ℝ => (2:ℝ)^(ε*(2-ε))*
      (A*|Elem.uEps ε|^(-2:ℝ)*(1+e ε))^(-ε*(2-ε)))
      (𝓝[>] 0) (𝓝 (1/16:ℝ)) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun ε : ℝ => ε*(2-ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ht.mul (tendsto_const_nhds.sub ht)
  have hn : Tendsto (fun ε : ℝ => -ε*(2-ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero,neg_mul] using hp.neg
  have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℝ)) (𝓝[>] 0) (𝓝 2)).rpow hp (Or.inl (by norm_num))
  have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => A) (𝓝[>] 0) (𝓝 A)).rpow hn (Or.inl hA.ne')
  have h3e : Tendsto (fun ε : ℝ => -4+2*ε) (𝓝[>] 0) (𝓝 (-4:ℝ)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul ht)
  have h3 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℝ)) (𝓝[>] 0) (𝓝 2)).rpow h3e (Or.inl (by norm_num))
  have h4e : Tendsto (fun ε : ℝ => 1+e ε) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add he
  have h4 := h4e.rpow hn (Or.inl one_ne_zero)
  have hf : Tendsto (fun ε : ℝ => (2:ℝ)^(ε*(2-ε))*A^(-ε*(2-ε))*
      (2:ℝ)^(-4+2*ε)*(1+e ε)^(-ε*(2-ε))) (𝓝[>] 0) (𝓝 (1/16:ℝ)) := by
    convert ((h1.mul h2).mul h3).mul h4 using 1
    norm_num
  apply hf.congr'
  have hepos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < 1+e ε := h4e.eventually (eventually_gt_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hepos] with ε hε heε
  have hu : 0 < |Elem.uEps ε| := by rw [Elem.abs_uEps]; positivity
  rw [Real.mul_rpow (by positivity : 0 ≤ A*|Elem.uEps ε|^(-2:ℝ)) heε.le,
    Real.mul_rpow hA.le (Real.rpow_nonneg hu.le _),← Real.rpow_mul hu.le,Elem.bn01_abs_rpow]
  have hexp : -((-2:ℝ)*(-ε*(2-ε))/ε)=-4+2*ε := by
    field_simp [(show 0 < ε from hε).ne']
    ring
  rw [hexp]
  ring

/-- Graph node MG-APP-MASS#constant-estimate:
the asymptotic factor eventually has the exact allowed bound1.29/16,
with strict room above its limit1/16. -/
theorem mgApp_gamma_factor_eventually {A : ℝ} (hA : 0 < A) (e : ℝ → ℝ)
    (he : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (2:ℝ)^(ε*(2-ε))*
      (A*|Elem.uEps ε|^(-2:ℝ)*(1+e ε))^(-ε*(2-ε)) ≤ 129/1600 := by
  exact ((mgApp_gamma_factor_limit hA e he).eventually
    (eventually_lt_nhds (show (1/16:ℝ)<129/1600 by norm_num))).mono (fun _ h => h.le)

/-- Graph node MG-APP-MASS#gamma-asymptotics:
the source error bound C*|u_epsilon|^delta, for any fixed positive delta,
forces the error to zero as epsilon tends to zero from above. The source
uses delta=2-alpha_n>0; the constant is fixed before epsilon. -/
theorem mgApp_error_tendsto_zero {δ C : ℝ} (hδ : 0 < δ) (e : ℝ → ℝ)
    (hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, |e ε| ≤ C*|Elem.uEps ε|^δ) :
    Tendsto e (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun ε : ℝ => |Elem.uEps ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero] using (Elem.bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).abs
  have hp : Tendsto (fun ε : ℝ => |Elem.uEps ε|^δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hδ.ne'] using hu.rpow_const (Or.inr hδ.le)
  apply squeeze_zero_norm'
  · simpa only [Real.norm_eq_abs] using hbound
  · simpa only [mul_zero] using tendsto_const_nhds.mul hp

/-- Graph node MG-APP-MASS#constant-estimate:
the printed positive-power background error bound suffices for the exact
small-epsilon factor bound1.29/16; no separate limit premise is needed. -/
theorem mgApp_gamma_factor_eventually_of_error_bound {A δ C : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) (e : ℝ → ℝ)
    (hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, |e ε| ≤ C*|Elem.uEps ε|^δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (2:ℝ)^(ε*(2-ε))*
      (A*|Elem.uEps ε|^(-2:ℝ)*(1+e ε))^(-ε*(2-ε)) ≤ 129/1600 :=
  mgApp_gamma_factor_eventually hA e (mgApp_error_tendsto_zero hδ e hbound)

end CriticalCollapse.Mgapp295
