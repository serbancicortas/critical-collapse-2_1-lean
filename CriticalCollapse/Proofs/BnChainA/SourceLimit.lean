module

public import CriticalCollapse.Proofs.Bnc04e.ActualRows
public import CriticalCollapse.Proofs.GtCt14b.Ball
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3, lower source convergence
: the three literal commuted forcing terms
converge uniformly from C3 radius and C2 scalar convergence.
The limit scalar is assumed only C2; no third derivative of it is used. -/
theorem bnc09RpLoc_sources_uniform_limit {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hu : UniqueDiffOn ℝ D)
    {rn φn : ℕ → ℝ × ℝ → ℝ} {r φ : ℝ × ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) D) (hφn : ∀ n, ContDiffOn ℝ 2 (φn n) D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (lr : UniformJetLimit 3 D rn r) (lp : UniformJetLimit 2 D φn φ) :
    TendstoUniformlyOn (fun n => thirdSource02 D (rn n) (φn n)) (thirdSource02 D r φ) atTop D ∧
    TendstoUniformlyOn (fun n => thirdSource11 D (rn n) (φn n)) (thirdSource11 D r φ) atTop D ∧
    TendstoUniformlyOn (fun n => thirdSource20 D (rn n) (φn n)) (thirdSource20 D r φ) atTop D := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let lift (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f D) : BoundedContinuousFunction D ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun p => f p,
      continuousOn_iff_continuous_domRestrict.mp hf⟩
  have lim {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
      (hfn : ∀ n, ContinuousOn (fn n) D) (hf : ContinuousOn f D)
      (hl : TendstoUniformlyOn fn f atTop D) :
      Tendsto (fun n => lift (fn n) (hfn n)) atTop (𝓝 (lift f hf)) := by
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hl
  have cU {f : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1 : ℕ) f D) :
      ContDiffOn ℝ k (partialU D f) D := Calc.contDiffOn_partialU hu hf
  have cV {f : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1 : ℕ) f D) :
      ContDiffOn ℝ k (partialV D f) D := Calc.contDiffOn_partialV hu hf
  have hruu := lim (fun n => (cU (cU (hrn n))).continuousOn) (cU (cU hr)).continuousOn
    lr.2.1.2.1.tendsto
  have hruv := lim (fun n => (cU (cV (hrn n))).continuousOn) (cU (cV hr)).continuousOn
    lr.2.2.2.1.tendsto
  have hrvv := lim (fun n => (cV (cV (hrn n))).continuousOn) (cV (cV hr)).continuousOn
    lr.2.2.2.2.tendsto
  have hruuu := lim (fun n => (cU (cU (cU (hrn n)))).continuousOn)
    (cU (cU (cU hr))).continuousOn lr.2.1.2.1.2.1.tendsto
  have hruuv := lim (fun n => (cU (cU (cV (hrn n)))).continuousOn)
    (cU (cU (cV hr))).continuousOn lr.2.2.2.1.2.1.tendsto
  have hruvv := lim (fun n => (cU (cV (cV (hrn n)))).continuousOn)
    (cU (cV (cV hr))).continuousOn lr.2.2.2.2.2.1.tendsto
  have hrvvv := lim (fun n => (cV (cV (cV (hrn n)))).continuousOn)
    (cV (cV (cV hr))).continuousOn lr.2.2.2.2.2.2.tendsto
  have hpu := lim (fun n => (cU (hφn n)).continuousOn) (cU hφ).continuousOn lp.2.1.tendsto
  have hpv := lim (fun n => (cV (hφn n)).continuousOn) (cV hφ).continuousOn lp.2.2.tendsto
  have hpuu := lim (fun n => (cU (cU (hφn n))).continuousOn) (cU (cU hφ)).continuousOn
    lp.2.1.2.1.tendsto
  have hpuv := lim (fun n => (cU (cV (hφn n))).continuousOn) (cU (cV hφ)).continuousOn
    lp.2.2.2.1.tendsto
  have hpvv := lim (fun n => (cV (cV (hφn n))).continuousOn) (cV (cV hφ)).continuousOn
    lp.2.2.2.2.tendsto
  have h02 := ((((hruv.const_mul (-2)).mul hpvv).sub ((hrvv.const_mul 4).mul hpuv)).sub
    (hruvv.mul hpv)).sub (hrvvv.mul hpu)
  have h11 := (((((hruv.const_mul (-4)).mul hpuv).sub (hruu.mul hpvv)).sub
    (hrvv.mul hpuu)).sub (hruuv.mul hpv)).sub (hruvv.mul hpu)
  have h20 := ((((hruu.const_mul (-4)).mul hpuv).sub ((hruv.const_mul 2).mul hpuu)).sub
    (hruuu.mul hpv)).sub (hruuv.mul hpu)
  refine ⟨?_,?_,?_⟩
  · have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h02
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    exact hh
  · have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h11
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    exact hh
  · have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h20
    apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    exact hh

end CriticalCollapse.BnChainA
