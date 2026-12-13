module

public import CriticalCollapse.Proofs.BnChainA.ForcingLimit
public import CriticalCollapse.Proofs.BnChainA.JetAlgebra
public import CriticalCollapse.Proofs.Defs146.Axc2bCalculus

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14 Defs146

/-- Graph node BNC09-06: the literal
AXC2b lower forcing fields L1,L2 converge from C2 radius and C1
scalar convergence alone. No second derivative of the limiting
scalar, source convergence, or norm convergence is an input. -/
theorem bnc0906_second_lower_sources_limit {D : Set (ℝ × ℝ)}
    (hK : IsCompact D) (hD : UniqueDiffOn ℝ D)
    {rn φn : ℕ → ℝ × ℝ → ℝ} {r φ : ℝ × ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 2 (rn n) D)
    (hφn : ∀ n, ContDiffOn ℝ 1 (φn n) D)
    (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 1 φ D)
    (lr : UniformJetLimit 2 D rn r) (lφ : UniformJetLimit 1 D φn φ) :
    TendstoUniformlyOn (fun n => axc2bL1 D (rn n) (φn n)) (axc2bL1 D r φ) atTop D ∧
      TendstoUniformlyOn (fun n => axc2bL2 D (rn n) (φn n)) (axc2bL2 D r φ) atTop D := by
  have mulLimit {an bn : ℕ → ℝ × ℝ → ℝ} {a b : ℝ × ℝ → ℝ}
      (can : ∀ n, ContinuousOn (an n) D) (cbn : ∀ n, ContinuousOn (bn n) D)
      (ca : ContinuousOn a D) (cb : ContinuousOn b D)
      (la : TendstoUniformlyOn an a atTop D) (lb : TendstoUniformlyOn bn b atTop D) :
      TendstoUniformlyOn (fun n p => an n p*bn n p) (fun p => a p*b p) atTop D :=
    BnChainA.bnc09RpLoc_jet_mul hK hD (fun n => contDiffOn_zero.mpr (can n))
      (fun n => contDiffOn_zero.mpr (cbn n)) (contDiffOn_zero.mpr ca) (contDiffOn_zero.mpr cb) la lb
  have rUn := fun n => Calc.contDiffOn_partialU hD (hrn n)
  have rVn := fun n => Calc.contDiffOn_partialV hD (hrn n)
  have rU := Calc.contDiffOn_partialU hD hr
  have rV := Calc.contDiffOn_partialV hD hr
  have cUU := fun n => (Calc.contDiffOn_partialU hD (rUn n)).continuousOn
  have cUV := fun n => (Calc.contDiffOn_partialU hD (rVn n)).continuousOn
  have cVU := fun n => (Calc.contDiffOn_partialV hD (rUn n)).continuousOn
  have cVV := fun n => (Calc.contDiffOn_partialV hD (rVn n)).continuousOn
  have cpU := fun n => (Calc.contDiffOn_partialU hD (hφn n)).continuousOn
  have cpV := fun n => (Calc.contDiffOn_partialV hD (hφn n)).continuousOn
  have bUU := (Calc.contDiffOn_partialU hD rU).continuousOn
  have bUV := (Calc.contDiffOn_partialU hD rV).continuousOn
  have bVU := (Calc.contDiffOn_partialV hD rU).continuousOn
  have bVV := (Calc.contDiffOn_partialV hD rV).continuousOn
  have bpU := (Calc.contDiffOn_partialU hD hφ).continuousOn
  have bpV := (Calc.contDiffOn_partialV hD hφ).continuousOn
  exact ⟨(mulLimit (fun n => (cUU n).neg) cpV bUU.neg bpV lr.2.1.2.1.neg lφ.2.2).sub
      (mulLimit cUV cpU bUV bpU lr.2.2.2.1 lφ.2.1),
    (mulLimit (fun n => (cVU n).neg) cpV bVU.neg bpV lr.2.1.2.2.neg lφ.2.2).sub
      (mulLimit cVV cpU bVV bpU lr.2.2.2.2 lφ.2.1)⟩

end CriticalCollapse.BnChainD
