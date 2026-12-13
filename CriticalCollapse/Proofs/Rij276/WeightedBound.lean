module

public import CriticalCollapse.Proofs.Rij276.WeightedWave
public import CriticalCollapse.Proofs.Rij276.WeightedBoundAlgebra
public import CriticalCollapse.Proofs.Rij276.SourceGeometry

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact

/-- Graph node RR-63A-C1, clause 6.3 (RR-63A-CLOSE L208–214;
arXiv v1 L.1194 first display): the actual weighted mixed derivative has
its explicit source majorant, C_W=sqrt(C_E)(|Lambda|+1). The domain
and smallness bounds are discharged from RIA-BC, rather than added. -/
theorem rr63aC1_weightedBound {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 →
      |partialU (regionK (c^2) K uIn)
        (partialV (regionK (c^2) K uIn) (weightedScalar r φ c)) p| ≤
        2*radiusConstant Λ (c^2)*Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2) +
        Real.sqrt (energyConstant Λ (c^2) K)*(|Λ|+1)*
          |p.1|^((1-c^2)*(3+2*c^2)/2)/Real.sqrt (r p) := by
  intro p hp hlt
  have hrp := hpos p hp hlt
  obtain ⟨hr,_,_,hru,hrv,hΩ,hsmall⟩ :=
    rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre p hp
  exact rr63aC1_weighted_bound_algebra hrp (Real.sqrt_pos.mpr hrp) (Real.sq_sqrt hr)
    (by unfold radiusConstant; positivity) (Real.sqrt_nonneg _) (by positivity) (by positivity)
    (hs.2.2.2.2.2.1 p hp).le hΩ hsmall
    (rr63aC1_forcing hΛ hc hc1 hK huIn hcut hs hpos hcentre p hp hlt)
    (rr63aC1_c0 hΛ hc hc1 hK huIn hcut hs hpos hcentre p hp).2 hru hrv
    (rr63aC1_weightedWave hs (regionK_subset_D0 hK) hp hlt hrp)

end CriticalCollapse.Rij276
