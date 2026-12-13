module

public import CriticalCollapse.Proofs.C3Fwd.LimitJets

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology

/-- Graph node P53G-CONV, simultaneous limits (P52-GAPS L268):
two uniform limits along the same auxiliary parameter combine into a
uniform limit of their pair, with that same parameter. -/
theorem p53gConv_uniform_prod
    {A Y Z I : Type*} [UniformSpace Y] [UniformSpace Z]
    {S : Set A} {l : Filter I} {F : I → A → Y} {G : I → A → Z}
    {f : A → Y} {g : A → Z}
    (hF : TendstoUniformlyOn F f l S) (hG : TendstoUniformlyOn G g l S) :
    TendstoUniformlyOn (fun i x => (F i x,G i x)) (fun x => (f x,g x)) l S := by
  intro w hw
  exact (tendsto_id.prodMk tendsto_id).eventually ((hF.prodMk hG) w hw)

/-- Graph node P53G-CONV, coordinate passage from first joint jets
(P52-GAPS L268–270): uniform convergence of the actual first Frechet jet
gives uniform convergence of each evaluated directional derivative. -/
theorem p53gConv_first_jet_limits
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {F : ℝ → E → Y} {f : E → Y}
    (hU : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (F ε) S)
      (iteratedFDerivWithin ℝ j f S) (𝓝[>] (0:ℝ)) S) :
    TendstoUniformlyOn F f (𝓝[>] (0:ℝ)) S ∧
      ∀ e : E, TendstoUniformlyOn (fun ε p => fderivWithin ℝ (F ε) S p e)
        (fun p => fderivWithin ℝ f S p e) (𝓝[>] (0:ℝ)) S := by
  refine ⟨p53gConv_zero_jet_limit (hU 0 (by omega)),?_⟩
  intro e
  have hder := p53gConv_zero_jet_limit
    (p53gConv_fderiv_jet_limit hS 0 (hU 1 le_rfl))
  exact (ContinuousLinearMap.apply ℝ Y e).uniformContinuous.comp_tendstoUniformlyOn hder

end CriticalCollapse.C3Fwd
