module

public import CriticalCollapse.Proofs.RrChainB.DeltaSystem

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4, L.519–525): the
first two jets of Xi retain the epsilon scaling correction to delta ell.
The constant log 2 disappears only after taking the within-domain jet. -/
theorem rr63Dc2E2_relativeLogJets
    {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 2 g D)
    (hGE : ContDiffOn ℝ 2 ge D)
    (hg : ∀ q ∈ D, 0 < g q) (he : ∀ q ∈ D, 0 < ge q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let Xi := fun q => Real.log (ge q)-Real.log (g q)
    let ell := logarithmicGammaDifference g ge eps
    partialV D Xi p = partialV D ell p-
      eps*(2-eps)*partialV D (fun q => Real.log (g q)) p ∧
    partialV D (partialV D Xi) p = partialV D (partialV D ell) p-
      eps*(2-eps)*partialV D (partialV D (fun q => Real.log (g q))) p := by
  intro Xi ell
  let L := fun q => Real.log (g q)
  let LE := fun q => Real.log (ge q)
  have hL : ContDiffOn ℝ 2 L D := hG.log (fun q hq => (hg q hq).ne')
  have hLE : ContDiffOn ℝ 2 LE D := hGE.log (fun q hq => (he q hq).ne')
  have hEll1 : EqOn (partialV D ell)
      (fun q => partialV D LE q-(1-eps)^2*partialV D L q) D := by
    intro q hq
    have dl := hL.differentiableOn (by norm_num) q hq
    have de := hLE.differentiableOn (by norm_num) q hq
    change partialV D (fun z => LE z-(eps*(2-eps)*Real.log 2+(1-eps)^2*L z)) q = _
    rw [partialV_sub (f := LE)
      (g := fun z => eps*(2-eps)*Real.log 2+(1-eps)^2*L z) (hD q hq) de
      ((differentiableWithinAt_const _).add (dl.const_mul _)),
      partialV_add (f := fun _ => eps*(2-eps)*Real.log 2)
        (g := fun z => (1-eps)^2*L z)
        (hD q hq) (differentiableWithinAt_const _) (dl.const_mul _),
      GT03.partialV_const_mul _ (hD q hq) dl]
    simp [partialV]
  have hXi1 : EqOn (partialV D Xi) (fun q => partialV D LE q-partialV D L q) D := by
    intro q hq
    exact partialV_sub (hD q hq)
      (hLE.differentiableOn (by norm_num) q hq)
      (hL.differentiableOn (by norm_num) q hq)
  have hEll2 : partialV D (partialV D ell) p =
      partialV D (partialV D LE) p-(1-eps)^2*partialV D (partialV D L) p := by
    rw [partialV_congr hEll1 hp,
      partialV_sub (hD p hp) (differentiableWithinAt_partialV hLE hD hp)
        ((differentiableWithinAt_partialV hL hD hp).const_mul _),
      GT03.partialV_const_mul _ (hD p hp) (differentiableWithinAt_partialV hL hD hp)]
  have hXi2 : partialV D (partialV D Xi) p =
      partialV D (partialV D LE) p-partialV D (partialV D L) p := by
    rw [partialV_congr hXi1 hp,
      partialV_sub (hD p hp) (differentiableWithinAt_partialV hLE hD hp)
        (differentiableWithinAt_partialV hL hD hp)]
  constructor
  · rw [hXi1 hp,hEll1 hp]
    ring
  · rw [hXi2,hEll2]
    ring

/-- Graph node RR-63-DC2-E2 (RR-63D-C2 §4.4, L.522–525):
the second relative-log estimate follows from delta ell and the
background second log jet. The scaling term is bounded by 2 epsilon,
and its weight is absorbed without any additional power loss. -/
theorem rr63Dc2E2_relativeLogSecondBound
    {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 2 g D)
    (hGE : ContDiffOn ℝ 2 ge D)
    (hg : ∀ q ∈ D, 0 < g q) (he : ∀ q ∈ D, 0 < ge q)
    {p : ℝ × ℝ} (hp : p ∈ D)
    {K Q V CE CL : ℝ} (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hV : 0 < V)
    (hCL : 0 ≤ CL) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hell : |partialV D (partialV D (logarithmicGammaDifference g ge eps)) p| ≤
      CE*eps*K^3/V^2*Q^2)
    (hlog : |partialV D (partialV D (fun q => Real.log (g q))) p| ≤ CL/V^2) :
    |partialV D (partialV D (fun q => Real.log (ge q)-Real.log (g q))) p| ≤
      (CE+2*CL)*eps*K^3/V^2*Q^2 := by
  have hscale : |eps*(2-eps)| ≤ 2*eps := by
    rw [abs_of_nonneg (mul_nonneg he0 (by linarith only [he1]))]
    nlinarith only [sq_nonneg eps]
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  have hK3 : 1 ≤ K^3 := by nlinarith only [hK,mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hK)]
  have hQ2 : 1 ≤ Q^2 := by nlinarith only [hQ]
  have hfac : 1 ≤ K^3*Q^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hQ2 (show 0 ≤ K^3 by positivity),hK3]
  rw [(rr63Dc2E2_relativeLogJets (eps := eps) hD hG hGE hg he hp).2]
  calc
    _ ≤ |partialV D (partialV D (logarithmicGammaDifference g ge eps)) p|+
        |eps*(2-eps)*partialV D (partialV D (fun q => Real.log (g q))) p| := abs_sub _ _
    _ ≤ CE*eps*K^3/V^2*Q^2+(2*eps)*(CL/V^2) := by rw [abs_mul]; gcongr
    _ ≤ CE*eps*K^3/V^2*Q^2+((2*eps)*(CL/V^2))*(K^3*Q^2) := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hfac)
    _ = _ := by ring

end CriticalCollapse.RrChainB
