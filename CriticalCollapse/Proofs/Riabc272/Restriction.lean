module

public import CriticalCollapse.Proofs.Riabc272.Uniqueness
public import CriticalCollapse.Proofs.Riabc272.RegionRegular

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Ri211

/-- Graph node RIA-BC, restriction compatibility:
the restriction of any source solution to a later initial cone coincides
with the solution constructed there. The within-domain centre derivative
is transported to the smaller region before invoking uniqueness. -/
theorem riaBc_restriction {Λ c K uIn uIn' : ℝ} (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn' : uIn' < 0)
    (hle : uIn ≤ uIn') (hcut : |uIn'| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (ht : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn') Ω' r' φ')
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hpos' : ∀ p ∈ regionK (c^2) K uIn', p.1 < p.2 → 0 < r' p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t)
    (hcentre' : ∀ t, (t,t) ∈ regionK (c^2) K uIn' → r' (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn') r' (t,t) = 1/2 ∧ Ω' (t,t) = 1 ∧
      φ' (t,t) = phiCenterLog c t) :
    EqOn Ω Ω' (regionK (c^2) K uIn') ∧ EqOn r r' (regionK (c^2) K uIn') ∧
      EqOn φ φ' (regionK (c^2) K uIn') := by
  have hsub : regionK (c^2) K uIn' ⊆ regionK (c^2) K uIn :=
    fun p hp => ⟨hle.trans hp.1,hp.2⟩
  have hUD := riaBc_region_uniqueDiff (sq_nonneg c) hK huIn'
    (riaBc_threshold_p1 hΛ hc hc1 hK huIn' hcut)
  have hsol := Model2.isDoubleNullSolution_mono hs hsub hUD
  apply riaBc_unique hΛ hK hsol ht (fun p hp => hpos p (hsub hp)) hpos'
  · intro t ht'
    have hp := hsub ht'
    have hh := hcentre t hp
    refine ⟨hh.1,?_,hh.2.2⟩
    exact (Model2.partialV_subset hsub hUD ht'
      (hs.2.2.2.1.differentiableOn (by norm_num) _ hp)).trans hh.2.1
  · exact hcentre'

end CriticalCollapse.Riabc272
