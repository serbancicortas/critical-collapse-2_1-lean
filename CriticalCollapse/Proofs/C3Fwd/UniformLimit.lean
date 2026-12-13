module

public import Mathlib
public import CriticalCollapse.Proofs.Goursat.Nonlinearity

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology

/-- Graph node P53G-CONV, analytic helper for C1 to C2
: an ordered epsilon-power Cauchy estimate in
any complete normed space gives a uniform limit with the same rate.
It applies independently to every derivative on the fixed compact K0;
it does not assert compatibility or classical differentiability of the
resulting derivative limits. -/
theorem p53gConv_uniform_limit_of_power_rate
    {X E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {S : Set X} {F : ℝ → X → E} {ε0 C χ : ℝ}
    (hε0 : 0 < ε0) (hχ : 0 < χ)
    (hCauchy : ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < ε0 →
      ∀ x ∈ S, ‖F δ x-F ε x‖ ≤ C*ε^χ) :
    ∃ g : X → E, TendstoUniformlyOn F g (𝓝[>] (0:ℝ)) S ∧
      ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ x ∈ S,
        ‖F ε x-g x‖ ≤ C*ε^χ := by
  classical
  have hχ0 : 0 ≤ χ := hχ.le
  have hcont : ContinuousAt (fun ε : ℝ => C*ε^χ) 0 := by fun_prop
  have hrate : Tendsto (fun ε : ℝ => C*ε^χ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hχ.ne',mul_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hUC : UniformCauchySeqOn F (𝓝[>] (0:ℝ)) S := by
    intro U hU
    obtain ⟨a,ha,hUa⟩ := Metric.mem_uniformity_dist.mp hU
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < ε0 ∧ C*ε^χ < a := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hε0).filter_mono nhdsWithin_le_nhds,
        hrate.eventually (eventually_lt_nhds ha)] with ε hε hε0' hr
      exact ⟨hε,hε0',hr⟩
    filter_upwards [he.prod_mk he] with p hp
    intro x hx
    apply hUa
    rw [dist_eq_norm]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact (hCauchy p.1 p.2 hp.1.1 hlt hp.2.2.1 x hx).trans_lt hp.2.2.2
    · simpa only [heq,sub_self,norm_zero] using ha
    · rw [norm_sub_rev]
      exact (hCauchy p.2 p.1 hp.2.1 hgt hp.1.2.1 x hx).trans_lt hp.1.2.2
  have hpoint (x : X) : ∃ z : E, x ∈ S → Tendsto (fun ε => F ε x) (𝓝[>] (0:ℝ)) (𝓝 z) := by
    by_cases hx : x ∈ S
    · obtain ⟨z,hz⟩ := cauchy_map_iff_exists_tendsto.mp (hUC.cauchy_map hx)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using hpoint
  refine ⟨g,hUC.tendstoUniformlyOn_of_tendsto hg,?_⟩
  intro ε hε hε0' x hx
  have ht := ((hg x hx).sub_const (F ε x)).norm
  have hb : ∀ᶠ δ in 𝓝[>] (0:ℝ), ‖F δ x-F ε x‖ ≤ C*ε^χ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with δ hδ hδε
    exact hCauchy δ ε hδ hδε hε0' x hx
  simpa only [norm_sub_rev] using le_of_tendsto ht hb

/-- Graph node P53G-CONV, squared-lapse value helper
(C-6): a uniform log-lapse Cauchy rate on K0
passes through the exponential. The compact-dependent log bound is fixed
before the two family parameters. Higher jets still require the source
chain-rule and derivative-limit argument. -/
theorem p53gConv_exp_difference {X : Type*} {S : Set X}
    {l : ℝ → X → ℝ} {M C χ ε δ : ℝ}
    (hδ : ∀ x ∈ S, |l δ x| ≤ M) (hε : ∀ x ∈ S, |l ε x| ≤ M)
    (hCauchy : ∀ x ∈ S, |l δ x-l ε x| ≤ C*ε^χ) :
    ∀ x ∈ S, |Real.exp (l δ x)-Real.exp (l ε x)| ≤ (Real.exp M*C)*ε^χ := by
  intro x hx
  calc
    _ ≤ Real.exp M*|l δ x-l ε x| := Goursat.abs_exp_sub_exp_le (hδ x hx) (hε x hx)
    _ ≤ Real.exp M*(C*ε^χ) := mul_le_mul_of_nonneg_left (hCauchy x hx) (Real.exp_pos M).le
    _ = _ := by ring

end CriticalCollapse.C3Fwd
