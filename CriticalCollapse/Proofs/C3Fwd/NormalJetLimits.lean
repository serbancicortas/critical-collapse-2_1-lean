module

public import CriticalCollapse.Proofs.C3Fwd.LimitJets
public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology

/-- Graph node P53G-CONV, coordinate evaluation of the joint jet
(P52-GAPS L268–273): every frozen normal derivative equals the joint
Frechet jet evaluated in repeated V directions, on the full closed
source carrier. -/
theorem p53gConv_normal_eq_frechet_jet
    {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    ((partialV D)^[n] f) p = iteratedFDerivWithin ℝ n f D p (fun _ => (0,1)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hd : ContDiffOn ℝ n (fderivWithin ℝ f D) D := hf.fderivWithin hD (by norm_cast)
    have hv : ContDiffOn ℝ n (partialV D f) D := Calc.contDiffOn_partialV hD hf
    rw [Function.iterate_succ_apply,ih hv]
    change iteratedFDerivWithin ℝ n (fun x => fderivWithin ℝ f D x (0,1)) D p (fun _ => (0,1)) = _
    rw [iteratedFDerivWithin_clm_apply_const_apply hD hd le_rfl hp,
      iteratedFDerivWithin_succ_apply_right hD hp]
    rfl

/-- Graph node P53G-CONV, uniform normal-jet control (P52-GAPS L268–273):
the scalar normal-jet distance is bounded by the joint Frechet-jet
distance with coefficient one. -/
theorem p53gConv_normal_jet_distance_le
    {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (n : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    dist (((partialV D)^[n] f) p) (((partialV D)^[n] g) p) ≤
      dist (iteratedFDerivWithin ℝ n f D p) (iteratedFDerivWithin ℝ n g D p) := by
  rw [p53gConv_normal_eq_frechet_jet hD n hf hp,p53gConv_normal_eq_frechet_jet hD n hg hp]
  have hh := (iteratedFDerivWithin ℝ n f D p-iteratedFDerivWithin ℝ n g D p).le_opNorm
    (fun _ => ((0:ℝ),(1:ℝ)))
  simpa only [dist_eq_norm,ContinuousMultilinearMap.sub_apply,Prod.norm_def,norm_zero,
    norm_one,max_eq_right (show (0:ℝ) ≤ 1 by norm_num),Finset.prod_const_one,mul_one] using hh

/-- Graph node P53G-CONV, uniform normal-jet limits (P52-GAPS L268–273):
convergence of a compatible joint jet implies convergence of the actual
within-domain normal jet, uniformly up to the incoming edge. -/
theorem p53gConv_normal_jet_limit
    {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) {ε0 : ℝ} (hε0 : 0 < ε0)
    (n : ℕ) {F : ℝ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hF : ∀ ε ∈ Ioo 0 ε0, ContDiffOn ℝ n (F ε) D) (hg : ContDiffOn ℝ n g D)
    (hU : TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ n (F ε) D)
      (iteratedFDerivWithin ℝ n g D) (𝓝[>] (0:ℝ)) D) :
    TendstoUniformlyOn (fun ε => ((partialV D)^[n] (F ε))) ((partialV D)^[n] g)
      (𝓝[>] (0:ℝ)) D := by
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro e he
  filter_upwards [hU e he,self_mem_nhdsWithin,
    (eventually_lt_nhds hε0).filter_mono nhdsWithin_le_nhds] with ε hε hε0' hεup p hp
  exact (p53gConv_normal_jet_distance_le hD n hg (hF ε ⟨hε0',hεup⟩) hp).trans_lt (hε p hp)

/-- Graph node P53G-CONV, boundary matching clause C3 (P52-GAPS L271–273):
normal jets equal to the background jets for every source member retain
that equality in the compatible joint limit, including at V=0. -/
theorem p53gConv_boundary_normal_jet
    {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) {ε0 : ℝ} (hε0 : 0 < ε0)
    (n : ℕ) {F : ℝ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hF : ∀ ε ∈ Ioo 0 ε0, ContDiffOn ℝ n (F ε) D) (hg : ContDiffOn ℝ n g D)
    (hU : TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ n (F ε) D)
      (iteratedFDerivWithin ℝ n g D) (𝓝[>] (0:ℝ)) D)
    {u b : ℝ} (hp : (u,0) ∈ D)
    (hmatch : ∀ ε ∈ Ioo 0 ε0, ((partialV D)^[n] (F ε)) (u,0)=b) :
    ((partialV D)^[n] g) (u,0)=b := by
  have ht := (p53gConv_normal_jet_limit hD hε0 n hF hg hU).tendsto_at hp
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hε0).filter_mono nhdsWithin_le_nhds] with ε hε hεup
  exact (hmatch ε ⟨hε,hεup⟩).symm

end CriticalCollapse.C3Fwd
