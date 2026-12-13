module

public import CriticalCollapse.Proofs.Ria279.UniformCutoffSeven
public import CriticalCollapse.Proofs.Rij276.Root

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Ri211 Riabc272 Rij276 GarfExact DoubleNull
open scoped ContDiff

/-- Graph node RR-63A-U, source-input assembly (RR-63A-CLOSE
L48–57,L103–142): one coefficient and cutoff supply every H/U-star/P1
input to the landed C2PHI and RIB exports, for every admissible parameter
and every source centre-data solution. Smoothness is within the domain. -/
theorem rr63aU_inputs7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C0 ≥ 3, ∃ U > 0, U ≤ 1 ∧ ∀ c K uIn : ℝ,
      (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      U ≤ bootstrapThreshold Λ (c^2) K ∧
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ →
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) →
      (∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
        φ (t,t) = phiCenterLog c t) →
      let D := regionK (c^2) K uIn
      |uIn| ≤ bootstrapThreshold Λ (c^2) K ∧
      C0*epsilonK (c^2) K uIn ≤ 1/64 ∧ K*|uIn|^(c^2+1) < 1 ∧
      HasCenterData D (phiCenterLog c) Ω r φ ∧
      ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ t, (t,t) ∈ D → r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
        Ω (t,t) = 1 ∧ partialV D Ω (t,t) = 0 ∧ φ (t,t) = phiCenterLog c t) ∧
      (∀ p ∈ D, |partialV D r p-1/2| ≤ C0*(r p)^2*(|p.1|/|p.2|)^(c^2)) ∧
      (∀ p ∈ D, |partialU D r p+1/2| ≤ C0*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|)) ∧
      (∀ p ∈ D, |r p-radius p| ≤ C0*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) ∧
      (∀ p ∈ D, Ω p ≤ C0*(|p.1|/|p.2|)^(c^2)) := by
  obtain ⟨C0,hC03,U,hU,hU1,H⟩ := rr63aU_cutoff7 hn hΛ
  refine ⟨C0,hC03,U,hU,hU1,?_⟩
  intro c K uIn hparam huIn huCut
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hc := hpar.1
  have hc1 := hpar.2.1
  have hK := hpar.2.2
  obtain ⟨hRC,_,_,hT,hsmall⟩ := H (c^2,K) hparam
  refine ⟨hT,?_⟩
  intro Ω r φ hs hpos hcentre D
  have hcut := huCut.trans hT
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  obtain ⟨hΩ,hr,hφ,_⟩ := regionI_jetsAndSmoothness hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hRad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hGeo := rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre
  refine ⟨hcut,hsmall |uIn| (abs_nonneg _) huCut,
    riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut,hdata,hΩ,hr,hφ,?_,?_,?_,?_,?_⟩
  · intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.2.2.2.2.2,hh.2.1⟩
  · intro p hp
    exact (hRad p hp).2.2.2.2.2.2.1.trans (by gcongr)
  · intro p hp
    have hr0 := (hdata.1 p hp).1
    exact (hRad p hp).2.2.2.2.2.2.2.1.trans (by gcongr)
  · intro p hp
    have hr0 := (hdata.1 p hp).1
    exact (hRad p hp).2.2.2.2.2.2.2.2.trans (by gcongr)
  · intro p hp
    exact (hGeo p hp).2.2.2.2.2.1.trans (by gcongr)

end CriticalCollapse.Ria279
