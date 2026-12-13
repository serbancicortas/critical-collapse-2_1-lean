module

public import CriticalCollapse.Proofs.Riabc272.GlobalBounds
public import CriticalCollapse.Proofs.Ri211.SourceGeometry

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Ri211 GarfExact CentreExt

/-- Graph node RIA-BC, global preliminary and radius estimates
: the assembled solution has all H-r bounds
with the exact C_0 and the quarter/three-quarter preliminary comparisons.
No radius or lapse estimate is added as a source premise. -/
theorem riaBc_global_radius_errors {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      1/4 ≤ partialV (regionK (c^2) K uIn) r p ∧
      partialV (regionK (c^2) K uIn) r p ≤ 3/4 ∧
      1/4 ≤ -partialU (regionK (c^2) K uIn) r p ∧
      -partialU (regionK (c^2) K uIn) r p ≤ 3/4 ∧
      (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
      |partialV (regionK (c^2) K uIn) r p-1/2| ≤
        radiusConstant Λ (c^2)*(r p)^2*(|p.1|/|p.2|)^(c^2) ∧
      |partialU (regionK (c^2) K uIn) r p+1/2| ≤ radiusConstant Λ (c^2)*
        min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
      |r p-radius p| ≤ radiusConstant Λ (c^2)*
        min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) := by
  let R := regionK (c^2) K uIn
  have H := riaBc_global_bounds hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hD0 : R ⊆ D0 := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hpast : ∀ p ∈ R, centreTriangle p.1 p.2 ⊆ R :=
    fun p hp => riaEs_region_triangle (sq_nonneg c) hK hp
  have hdiag (t : ℝ) (ht : (t,t) ∈ R) :
      UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ R} t := by
    obtain ⟨a,b,hab,hpT,hTR⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 (t,t) ht
    apply (uniqueDiffOn_Icc hab t ⟨hpT.1,hpT.2.2⟩).mono
    intro z hz
    exact hTR ⟨hz.1,le_rfl,hz.2⟩
  have hcond := riaBc_threshold_conditions hΛ hc hc1 hK (abs_nonneg uIn) hcut
  have hβ : 0 ≤ (2-c^2*(c^2+1))/2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-c^2) (by positivity : 0 ≤ c^2+2)]
  have hq : ∀ i, ∀ p ∈ R, bootstrapQ c R Ω r φ i p ≤ 1 :=
    fun i p hp => ((H p hp).1 i).trans (by norm_num)
  have hrad := riaBc_bootstrap_radius hs (Subset.rfl : R ⊆ R) (Subset.rfl : R ⊆ R) hpast
    (fun t ht => (hcentre t ht).1) huIn hβ hcond.2.1 (hq 2)
  have hΩ := riaBc_bootstrap_lapse hs (Subset.rfl : R ⊆ R) (Subset.rfl : R ⊆ R) hK huIn hβ hcond.2.1
    (fun p hp => ⟨(hrad p hp).1,(hrad p hp).2.1⟩) (hq 1)
  have herr := riaBc_radius_errors hΛ hc hc1 hs hdata hD0 hdiag (Subset.rfl : R ⊆ R) hD0 hpast hΩ
  have hsmall : radiusConstant Λ (c^2)*epsilonK (c^2) K uIn ≤ 1/64 := by
    have hh := hcond.2.2.2.1
    dsimp only [epsilonK]
    nlinarith only [hh]
  have hgeom := riaEs_source_geometry hc hc1 hK huIn (le_max_left _ _) hsmall
    hs hdata (Subset.rfl : R ⊆ R) hpast
    (fun p hp => (herr p hp).1) (fun p hp => (herr p hp).2.1) (fun p hp => (herr p hp).2.2)
  intro p hp
  exact ⟨(hgeom p hp).1,(hgeom p hp).2.1,(hgeom p hp).2.2.1,
    (hgeom p hp).2.2.2.1,(hgeom p hp).2.2.2.2.1,(hgeom p hp).2.2.2.2.2,herr p hp⟩

end CriticalCollapse.Riabc272
