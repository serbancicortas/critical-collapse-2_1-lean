module

public import CriticalCollapse.Proofs.Elem.LoopBanach
public import CriticalCollapse.Proofs.BnChainA.RelativeRadius

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Finset

/-- Graph node BNC09-06, second-jet loop resolvent
: the source's one-step bound 3 c_theta and
two-step bound 1/2 give the exact inverse bound 2(1+3 c_theta),
the resolvent difference identity, and norm convergence of the
actual fixed points. All components are pointwise Banach-space
objects; no almost-everywhere conclusion is substituted. -/
theorem bnc0906_second_jet_resolvent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {cθ : ℝ} {An : ℕ → E →L[ℝ] E} {A : E →L[ℝ] E}
    {bn Zn : ℕ → E} {b Z : E}
    (hAn : ∀ n, ‖An n‖ ≤ 3*cθ) (hAn2 : ∀ n, ‖An n^2‖ ≤ 1/2)
    (hA : Tendsto An atTop (𝓝 A)) (hb : Tendsto bn atTop (𝓝 b))
    (hZ : Z=A Z+b) (hZn : ∀ n, Zn n=An n (Zn n)+bn n) :
    (∀ n, IsUnit (1-An n) ∧ ‖Ring.inverse (1-An n)‖ ≤ 2*(1+3*cθ)) ∧
    (∀ n, Zn n-Z = Ring.inverse (1-An n) ((An n-A) Z+bn n-b)) ∧
    Tendsto Zn atTop (𝓝 Z) := by
  have hres := Elem.bnc09_04_loopBanach_converge An A bn b Z Zn
    (3*cθ) (1/2) 2 (by norm_num) hAn hAn2 hA hb hZ hZn
  refine ⟨?_,hres⟩
  intro n
  have hinv := Elem.bnc09_04_loopBanach (An n) (3*cθ) (1/2) 2
    (hAn n) (hAn2 n) (by norm_num)
  refine ⟨hinv.1,?_⟩
  convert hinv.2 using 1
  norm_num [Finset.sum_range_succ]
  ring

/-- Graph node BNC09-06, singular radius-ratio convergence
: C¹ radius convergence controls the relative
radius uniformly up to the punctured corner, by the source lower
bound r >= (x+y)/4. This reuses the proved ratio estimate from
part A without a spurious positive radius minimum at the corner. -/
theorem bnc0906_relative_radius {c η : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} {rn : ℕ → ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (Bnc181.bnc09Quadrant c η))
    (hrn : ∀ n, ContDiffOn ℝ 1 (rn n) (Bnc181.bnc09Quadrant c η))
    (hr0 : r (c,c)=0) (hrn0 : ∀ n, rn n (c,c)=0)
    (hrlow : ∀ p ∈ Bnc181.bnc09Quadrant c η, (p.2-p.1)/4 ≤ r p)
    (hgrad : TendstoUniformlyOn
      (fun n => fderivWithin ℝ (rn n) (Bnc181.bnc09Quadrant c η))
      (fderivWithin ℝ r (Bnc181.bnc09Quadrant c η)) atTop (Bnc181.bnc09Quadrant c η)) :
    TendstoUniformlyOn (fun n p => rn n p/r p) (fun _ => 1) atTop
      (Bnc181.bnc09Quadrant c η \ {(c,c)}) :=
  BnChainA.bnc09RpLoc_radius_ratio_uniform_limit hη hr hrn hr0 hrn0 hrlow hgrad

end CriticalCollapse.BnChainD
