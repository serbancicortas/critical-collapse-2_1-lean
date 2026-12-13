module

public import CriticalCollapse.Proofs.C3Fwd.JointLimit
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology
open scoped Uniformity

/-- Graph node P53G-CONV, nonlinear limit passage (P52-GAPS L268–270):
locally uniform convergence to a continuous field is preserved by a map
continuous at every value of that field. In particular, no common compact
range for the approximating jets has to be assumed. -/
theorem p53gConv_continuous_composition
    {A Y Z I : Type*} [TopologicalSpace A] [UniformSpace Y] [UniformSpace Z]
    {S : Set A} {l : Filter I} {F : I → A → Y} {f : A → Y} {g : Y → Z}
    (hF : TendstoLocallyUniformlyOn F f l S) (hf : ContinuousOn f S)
    (hg : ∀ x ∈ S, ContinuousAt g (f x)) :
    TendstoLocallyUniformlyOn (fun i x => g (F i x)) (fun x => g (f x)) l S := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hF ⊢
  intro x hx
  have hbase : Tendsto (fun p : I × A => f p.2) (l ×ˢ 𝓝[S] x) (𝓝 (f x)) :=
    (hf x hx).tendsto.comp tendsto_snd
  have happ : Tendsto (fun p : I × A => F p.1 p.2) (l ×ˢ 𝓝[S] x) (𝓝 (f x)) :=
    hbase.congr_uniformity (hF x hx)
  exact (tendsto_right_nhds_uniformity.comp ((hg x hx).tendsto.comp hbase)).uniformity_trans
    (tendsto_left_nhds_uniformity.comp ((hg x hx).tendsto.comp happ))

/-- Graph node P53G-CONV, closed-interval derivative passage
(P52-GAPS L268–270): uniform limits of a field and its actual interval
derivative give the derivative of the same limit, at both endpoints as
well as in the interior. -/
theorem p53gConv_derivative_limit_on_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b ε₀ : ℝ} {F H : ℝ → ℝ → E} {f h : ℝ → E}
    (hab : a < b) (hε₀ : 0 < ε₀)
    (hF : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc a b, HasDerivWithinAt (F ε) (H ε t) (Icc a b) t)
    (hval : TendstoUniformlyOn F f (𝓝[>] (0:ℝ)) (Icc a b))
    (hder : TendstoUniformlyOn H h (𝓝[>] (0:ℝ)) (Icc a b))
    (hc : ContinuousOn h (Icc a b)) :
    ∀ t ∈ Icc a b, HasDerivWithinAt f (h t) (Icc a b) t := by
  have hcl : closure (interior (Icc a b))=Icc a b := by
    rw [interior_Icc,closure_Ioo hab.ne]
  have hdu := (ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).uniformContinuous
    |>.comp_tendstoUniformlyOn hder
  have hdc : ContinuousOn (fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (h t)) (Icc a b) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ E (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hc
  exact p53gConv_closed_frechet_derivative (convex_Icc a b) hcl hε₀ hF hval hdu hdc

end CriticalCollapse.C3Fwd
