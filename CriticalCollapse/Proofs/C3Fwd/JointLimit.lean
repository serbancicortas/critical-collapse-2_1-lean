module

public import CriticalCollapse.Proofs.C3Fwd.UniformLimit
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology

/-- Graph node P53G-CONV, joint derivative compatibility
(P52-GAPS L268–273): uniform convergence of the functions and their
Frechet derivatives on a closed convex carrier identifies the joint
within-domain derivative of the limit, including every boundary point.
The carrier is the closure of its interior, as for the source rectangles. -/
theorem p53gConv_closed_frechet_derivative
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {ε0 : ℝ} {F : ℝ → E → G} {dF : ℝ → E → E →L[ℝ] G}
    {g : E → G} {Dg : E → E →L[ℝ] G}
    (hS : Convex ℝ S) (hcl : closure (interior S)=S) (hε0 : 0 < ε0)
    (hF : ∀ ε ∈ Ioo 0 ε0, ∀ x ∈ S, HasFDerivWithinAt (F ε) (dF ε x) S x)
    (hU : TendstoUniformlyOn F g (𝓝[>] (0:ℝ)) S)
    (hDU : TendstoUniformlyOn dF Dg (𝓝[>] (0:ℝ)) S)
    (hDc : ContinuousOn Dg S) :
    ∀ x ∈ S, HasFDerivWithinAt g (Dg x) S x := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε0).filter_mono nhdsWithin_le_nhds] with ε hε hεup
    exact ⟨hε,hεup⟩
  have hgc : ContinuousOn g S := hU.continuousOn
    (hsmall.mono (fun ε hε => fun x hx => (hF ε hε x hx).continuousWithinAt)).frequently
  have hgi : ∀ x ∈ interior S, HasFDerivAt g (Dg x) x := by
    intro x hx
    have hY : interior S ∈ 𝓝 x := isOpen_interior.mem_nhds hx
    have hSN : S ∈ 𝓝 x := mem_of_superset hY interior_subset
    have hD := hDU.tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hSN)
    have hf : ∀ᶠ p : ℝ × E in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x,
        HasFDerivAt (F p.1) (dF p.1 p.2) p.2 := by
      apply eventually_prod_iff.mpr
      refine ⟨fun ε => ε ∈ Ioo 0 ε0,hsmall,fun y => y ∈ interior S,hY,?_⟩
      intro ε hε y hy
      exact (hF ε hε y (interior_subset hy)).hasFDerivAt
        (mem_interior_iff_mem_nhds.mp hy)
    exact hasFDerivAt_of_tendstoUniformlyOnFilter hD hf
      (eventually_of_mem hSN (fun y hy => hU.tendsto_at hy))
  intro x hx
  have hd : DifferentiableOn ℝ g (interior S) :=
    fun y hy => (hgi y hy).differentiableAt.differentiableWithinAt
  have hc : ∀ y ∈ closure (interior S), ContinuousWithinAt g (interior S) y := by
    intro y hy
    rw [hcl] at hy
    exact (hgc y hy).mono interior_subset
  have ht : Tendsto (fun y => fderiv ℝ g y) (𝓝[interior S] x) (𝓝 (Dg x)) :=
    ((hDc x hx).mono interior_subset).congr'
      ((show ∀ᶠ y in 𝓝[interior S] x, y ∈ interior S from self_mem_nhdsWithin).mono
        (fun y hy => (hgi y hy).fderiv.symm))
  have hh := hasFDerivWithinAt_closure_of_tendsto_fderiv hd hS.interior isOpen_interior hc ht
  simpa only [hcl] using hh

/-- Graph node P53G-CONV, curry-isometry step (P52-GAPS L268–269):
jet distances for the derivative are exactly the next-order jet distances. -/
theorem p53gConv_derivative_jet_distance
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {x : E} (hx : x ∈ S)
    (f g : E → G) (j : ℕ) :
    dist (iteratedFDerivWithin ℝ j (fderivWithin ℝ f S) S x)
      (iteratedFDerivWithin ℝ j (fderivWithin ℝ g S) S x) =
    dist (iteratedFDerivWithin ℝ (j+1) f S x) (iteratedFDerivWithin ℝ (j+1) g S x) := by
  rw [iteratedFDerivWithin_succ_eq_comp_right hS hx,
    iteratedFDerivWithin_succ_eq_comp_right hS hx]
  simp only [Function.comp_apply,LinearIsometryEquiv.dist_map]

universe u

/-- Graph node P53G-CONV, joint closed-domain Ck compactness
(P52-GAPS L268–273): a uniform power Cauchy estimate for all Frechet jets
on a closed convex carrier produces one classical Cn limit, with all
actual within-domain Frechet jets converging uniformly at the same rate.
This applies jointly on the source two-dimensional closed rectangles. -/
theorem p53gConv_closed_Ck (n : ℕ)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {ε0 C χ : ℝ}
    (hS : Convex ℝ S) (hcl : closure (interior S)=S)
    (hUnique : UniqueDiffOn ℝ S) (hε0 : 0 < ε0) (hχ : 0 < χ) :
    ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      (F : ℝ → E → G),
      (∀ ε ∈ Ioo 0 ε0, ContDiffOn ℝ n (F ε) S) →
      (∀ j ≤ n, ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < ε0 → ∀ x ∈ S,
        ‖iteratedFDerivWithin ℝ j (F δ) S x-iteratedFDerivWithin ℝ j (F ε) S x‖ ≤ C*ε^χ) →
      ∃ g : E → G, ContDiffOn ℝ n g S ∧ ∀ j ≤ n,
        TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F ε) S)
          (iteratedFDerivWithin ℝ j g S) (𝓝[>] (0:ℝ)) S ∧
        ∀ ε ∈ Ioo 0 ε0, ∀ x ∈ S,
          ‖iteratedFDerivWithin ℝ j (F ε) S x-iteratedFDerivWithin ℝ j g S x‖ ≤ C*ε^χ := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε0 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε0).filter_mono nhdsWithin_le_nhds] with ε hε hεup
    exact ⟨hε,hεup⟩
  induction n with
  | zero =>
    intro G _ _ _ F hF hCauchy
    obtain ⟨g,hg,hr⟩ := p53gConv_uniform_limit_of_power_rate (F := F) (C := C) hε0 hχ
      (by intro δ ε hδ hδε hεup x hx
          simpa only [← dist_eq_norm,dist_iteratedFDerivWithin_zero] using
            hCauchy 0 le_rfl δ ε hδ hδε hεup x hx)
    have hgc : ContinuousOn g S := hg.continuousOn
      (hsmall.mono (fun ε hε => (hF ε hε).continuousOn)).frequently
    refine ⟨g,contDiffOn_zero.mpr hgc,?_⟩
    intro j hj
    have hj0 : j=0 := by omega
    subst j
    constructor
    · rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
      intro e he
      filter_upwards [hg e he] with ε hε x hx
      simpa only [dist_iteratedFDerivWithin_zero] using hε x hx
    · intro ε hε x hx
      simpa only [← dist_eq_norm,dist_iteratedFDerivWithin_zero] using hr ε hε.1 hε.2 x hx
  | succ n ih =>
    intro G _ _ _ F hF hCauchy
    let dF := fun ε => fderivWithin ℝ (F ε) S
    have hdF : ∀ ε ∈ Ioo 0 ε0, ContDiffOn ℝ n (dF ε) S :=
      fun ε hε => (hF ε hε).fderivWithin hUnique (by norm_cast)
    have hdC : ∀ j ≤ n, ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < ε0 → ∀ x ∈ S,
        ‖iteratedFDerivWithin ℝ j (dF δ) S x-iteratedFDerivWithin ℝ j (dF ε) S x‖ ≤ C*ε^χ := by
      intro j hj δ ε hδ hδε hεup x hx
      simpa only [dF,← dist_eq_norm,p53gConv_derivative_jet_distance hUnique hx] using
        hCauchy (j+1) (by omega) δ ε hδ hδε hεup x hx
    obtain ⟨Dg,hDg,hDjets⟩ := ih (E →L[ℝ] G) dF hdF hdC
    obtain ⟨g,hg,hr⟩ := p53gConv_uniform_limit_of_power_rate (F := F) (C := C) hε0 hχ
      (by intro δ ε hδ hδε hεup x hx
          simpa only [← dist_eq_norm,dist_iteratedFDerivWithin_zero] using
            hCauchy 0 (by omega) δ ε hδ hδε hεup x hx)
    have hDU : TendstoUniformlyOn dF Dg (𝓝[>] (0:ℝ)) S := by
      have hh := (hDjets 0 (Nat.zero_le n)).1
      rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
      intro e he
      filter_upwards [hh e he] with ε hε x hx
      simpa only [dist_iteratedFDerivWithin_zero] using hε x hx
    have hderiv := p53gConv_closed_frechet_derivative hS hcl hε0
      (fun ε hε x hx => ((hF ε hε).differentiableOn (by simp) x hx).hasFDerivWithinAt)
      hg hDU hDg.continuousOn
    have heq : EqOn (fderivWithin ℝ g S) Dg S := fun x hx => (hderiv x hx).fderivWithin (hUnique x hx)
    have hreg : ContDiffOn ℝ (n+1:ℕ) g S := by
      rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hUnique]
      exact ⟨by simp,⟨Dg,hDg,hderiv⟩⟩
    refine ⟨g,hreg,?_⟩
    intro j hj
    cases j with
    | zero =>
      constructor
      · rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
        intro e he
        filter_upwards [hg e he] with ε hε x hx
        simpa only [dist_iteratedFDerivWithin_zero] using hε x hx
      · intro ε hε x hx
        simpa only [← dist_eq_norm,dist_iteratedFDerivWithin_zero] using hr ε hε.1 hε.2 x hx
    | succ j =>
      obtain ⟨hU,hR⟩ := hDjets j (by omega)
      have hdist (ε : ℝ) (x : E) (hx : x ∈ S) :
          dist (iteratedFDerivWithin ℝ (j+1) (F ε) S x) (iteratedFDerivWithin ℝ (j+1) g S x) =
          dist (iteratedFDerivWithin ℝ j (dF ε) S x) (iteratedFDerivWithin ℝ j Dg S x) := by
        rw [← p53gConv_derivative_jet_distance hUnique hx,
          iteratedFDerivWithin_congr heq hx j]
      constructor
      · rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
        intro e he
        filter_upwards [hU e he] with ε hε x hx
        rw [dist_comm,hdist ε x hx]
        simpa only [dist_comm] using hε x hx
      · intro ε hε x hx
        simpa only [← dist_eq_norm,hdist ε x hx] using hR ε hε x hx

end CriticalCollapse.C3Fwd
