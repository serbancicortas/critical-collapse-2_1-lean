module

public import CriticalCollapse.Proofs.C3Fwd.JointLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology

/-- Graph node P53G-CONV, derivative-limit shift (P52-GAPS L268–273):
uniform convergence of the next Frechet jet is exactly uniform convergence
of the corresponding jet of the within-domain derivative. -/
theorem p53gConv_fderiv_jet_limit
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {F : ℝ → E → G} {g : E → G}
    (j : ℕ)
    (hU : TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ (j+1) (F ε) S)
      (iteratedFDerivWithin ℝ (j+1) g S) (𝓝[>] (0:ℝ)) S) :
    TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (fderivWithin ℝ (F ε) S) S)
      (iteratedFDerivWithin ℝ j (fderivWithin ℝ g S) S) (𝓝[>] (0:ℝ)) S := by
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro e he
  filter_upwards [hU e he] with ε hε x hx
  rw [dist_comm,p53gConv_derivative_jet_distance hS hx,dist_comm]
  exact hε x hx

/-- Graph node P53G-CONV, coordinate partial compatibility
(P52-GAPS L268–273): a twice differentiable source field has the expected
second directional derivative within the full closed carrier. -/
theorem p53gConv_second_directional_derivative
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {f : E → G}
    (hf : ContDiffOn ℝ 2 f S) {p : E} (hp : p ∈ S) (e b : E) :
    fderivWithin ℝ (fun x => fderivWithin ℝ f S x b) S p e =
      fderivWithin ℝ (fderivWithin ℝ f S) S p e b := by
  have hreg : ContDiffOn ℝ 1 (fderivWithin ℝ f S) S := hf.fderivWithin hS (by norm_num)
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ f S) S p :=
    hreg.differentiableOn one_ne_zero p hp
  rw [fderivWithin_clm_apply (hS p hp) hd (differentiableWithinAt_const (c := b))]
  simp

/-- Graph node P53G-CONV, order-zero jet identification (P52-GAPS L268):
uniform convergence of zero Frechet jets is uniform convergence of values. -/
theorem p53gConv_zero_jet_limit
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set E} {H : ℝ → E → Y} {h : E → Y}
    (h0 : TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ 0 (H ε) S)
      (iteratedFDerivWithin ℝ 0 h S) (𝓝[>] (0:ℝ)) S) :
    TendstoUniformlyOn H h (𝓝[>] (0:ℝ)) S := by
  rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
  intro d hd
  filter_upwards [h0 d hd] with ε hε x hx
  simpa only [dist_iteratedFDerivWithin_zero] using hε x hx

/-- Graph node P53G-CONV, passage to coordinate jets (P52-GAPS L268–273):
convergence of joint Frechet jets through order two gives the pointwise
limits of every first and second frozen coordinate derivative, including
all boundary points of the source rectangle. -/
theorem p53gConv_directional_jet_limits
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {ε0 : ℝ} (hε0 : 0 < ε0)
    {F : ℝ → E → G} {g : E → G}
    (hF : ∀ ε ∈ Ioo 0 ε0, ContDiffOn ℝ 2 (F ε) S)
    (hg : ContDiffOn ℝ 2 g S)
    (hU : ∀ j ≤ 2,
      TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F ε) S)
        (iteratedFDerivWithin ℝ j g S) (𝓝[>] (0:ℝ)) S)
    {p : E} (hp : p ∈ S) (e b : E) :
    Tendsto (fun ε => F ε p) (𝓝[>] (0:ℝ)) (𝓝 (g p)) ∧
    Tendsto (fun ε => fderivWithin ℝ (F ε) S p e)
      (𝓝[>] (0:ℝ)) (𝓝 (fderivWithin ℝ g S p e)) ∧
    Tendsto (fun ε => fderivWithin ℝ
      (fun x => fderivWithin ℝ (F ε) S x b) S p e)
      (𝓝[>] (0:ℝ))
      (𝓝 (fderivWithin ℝ (fun x => fderivWithin ℝ g S x b) S p e)) := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε0).filter_mono nhdsWithin_le_nhds] with ε hε hεup
    exact ⟨hε,hεup⟩
  have hval := (p53gConv_zero_jet_limit (hU 0 (by omega))).tendsto_at hp
  have hdU := p53gConv_zero_jet_limit (p53gConv_fderiv_jet_limit hS 0 (hU 1 (by omega)))
  have hddU := p53gConv_zero_jet_limit (p53gConv_fderiv_jet_limit hS 0
    (p53gConv_fderiv_jet_limit hS 1 (hU 2 le_rfl)))
  have hd := ((ContinuousLinearMap.apply ℝ G e).continuous.tendsto
    (fderivWithin ℝ g S p)).comp (hdU.tendsto_at hp)
  have hdd₁ := ((ContinuousLinearMap.apply ℝ (E →L[ℝ] G) e).continuous.tendsto
    (fderivWithin ℝ (fderivWithin ℝ g S) S p)).comp (hddU.tendsto_at hp)
  have hdd := ((ContinuousLinearMap.apply ℝ G b).continuous.tendsto
    (fderivWithin ℝ (fderivWithin ℝ g S) S p e)).comp hdd₁
  refine ⟨hval,hd,?_⟩
  rw [p53gConv_second_directional_derivative hS hg hp e b]
  exact hdd.congr' (hsmall.mono (fun ε hε =>
    (p53gConv_second_directional_derivative hS (hF ε hε) hp e b).symm))

end CriticalCollapse.C3Fwd
