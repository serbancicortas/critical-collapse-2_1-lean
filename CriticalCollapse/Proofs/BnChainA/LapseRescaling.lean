module

public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BN-02(iv), exact lapse algebra (TeX L.2686–2692): the actual perturbed lapse and the
Jacobian of the prescribed outgoing chart give the source rescaling.
The logarithmic quotient identity is used for actual positive lapses;
no lapse is defined by the conclusion. -/
theorem bn02_lapse_rescaling_algebra {Ω Ωε slope U a ε : ℝ}
    (hΩ : 0 < Ω) (hΩε : 0 < Ωε) (hslope : 0 < slope) (hU : 0 < U)
    (hlog : Real.log (Ωε/slope) =
      (1-ε)^2*Real.log (Ω/slope)+ε*(2-ε)*Real.log 2) :
    Ωε/(2*U^a/(Ω/slope))^(ε*(2-ε)) = U^(-ε*a*(2-ε))*Ω := by
  have hγ : 0 < Ω/slope := div_pos hΩ hslope
  have hbase : 0 < 2*U^a/(Ω/slope) := by positivity
  have hJ : 0 < (2*U^a/(Ω/slope))^(ε*(2-ε)) :=
    Real.rpow_pos_of_pos hbase _
  apply Real.log_injOn_pos (div_pos hΩε hJ)
    (show 0 < U^(-ε*a*(2-ε))*Ω from mul_pos (Real.rpow_pos_of_pos hU _) hΩ)
  rw [Real.log_div hΩε.ne' hslope.ne',Real.log_div hΩ.ne' hslope.ne'] at hlog
  rw [Real.log_div hΩε.ne' hJ.ne',Real.log_rpow hbase,
    Real.log_div (by positivity : (2*U^a:ℝ) ≠ 0) hγ.ne',
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.rpow_pos_of_pos hU a).ne',
    Real.log_rpow hU,Real.log_div hΩ.ne' hslope.ne',
    Real.log_mul (Real.rpow_pos_of_pos hU _).ne' hΩ.ne',Real.log_rpow hU]
  nlinarith [hlog]

/-- Graph node BN-02(iv), actual source chart (TeX L.2686–2692):
substituting the actual background lapse and within-domain radius slope
identifies the quotient by the actual chart derivative. -/
theorem bn02_actual_lapse_rescaling {n : ℕ} {uIn V0 ε V Ωε : ℝ}
    {Ω r : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hΩ : 0 < Ω (Elem.uEps ε,V)) (hΩε : 0 < Ωε)
    (hslope : 0 < partialV (B0.regionExt uIn V0) r (Elem.uEps ε,V))
    (hlog : Real.log (Ωε/partialV (B0.regionExt uIn V0) r (Elem.uEps ε,V)) =
      (1-ε)^2*Real.log (Ω (Elem.uEps ε,V)/
        partialV (B0.regionExt uIn V0) r (Elem.uEps ε,V))+ε*(2-ε)*Real.log 2) :
    Ωε/bnTildeJacobian n uIn V0 Ω r ε V =
      |Elem.uEps ε|^(-ε*Elem.b0c n^2*(2-ε))*Ω (Elem.uEps ε,V) := by
  exact bn02_lapse_rescaling_algebra hΩ hΩε hslope
    (abs_pos.mpr (Elem.uEps_neg hε).ne) hlog

/-- Graph node BN-02(iv), exact cutoff rescaling: the lapse multiplier tends to 4 to the power c squared. -/
theorem bn02_lapse_scale_identity {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    |Elem.uEps ε|^(-ε*a*(2-ε)) = (2:ℝ)^(a*(2-ε)) := by
  rw [Elem.bn01_abs_rpow]
  congr 1
  field_simp [hε.ne']

/-- Graph node BN-02(iv), source O(1) claim: two fixed positive bounds precede every small epsilon,
and the multiplier has the asserted finite nonzero limit. -/
theorem bn02_lapse_scale_bounds (a : ℝ) (ha : 0 ≤ a) :
    (∀ ε ∈ Ioo (0:ℝ) 1,
      (2:ℝ)^a ≤ |Elem.uEps ε|^(-ε*a*(2-ε)) ∧
      |Elem.uEps ε|^(-ε*a*(2-ε)) ≤ (4:ℝ)^a) ∧
    Tendsto (fun ε => |Elem.uEps ε|^(-ε*a*(2-ε))) (𝓝[>] 0) (𝓝 ((4:ℝ)^a)) := by
  have h4 : (2:ℝ)^(a*2) = (4:ℝ)^a := by
    rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  constructor
  · intro ε hε
    rw [bn02_lapse_scale_identity hε.1]
    constructor
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      nlinarith [ha,hε.2]
    · rw [← h4]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      nlinarith [ha,hε.1]
  · have he : (fun ε : ℝ => |Elem.uEps ε|^(-ε*a*(2-ε))) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => (2:ℝ)^(a*(2-ε))) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact bn02_lapse_scale_identity hε a
    have hc : Continuous (fun ε : ℝ => (2:ℝ)^(a*(2-ε))) :=
      (Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp (by fun_prop)
    have ht : Tendsto (fun ε : ℝ => (2:ℝ)^(a*(2-ε)))
        (𝓝[>] 0) (𝓝 ((2:ℝ)^(a*(2-0)))) :=
      (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    simp only [sub_zero,h4] at ht
    exact ht.congr' he.symm

end CriticalCollapse.BnChainA
