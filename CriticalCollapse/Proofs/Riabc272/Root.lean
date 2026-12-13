module

public import CriticalCollapse.Proofs.Riabc272.Assembly
public import CriticalCollapse.Proofs.Riabc272.ArtificialCut
public import CriticalCollapse.Proofs.Riabc272.Comparisons
public import CriticalCollapse.Proofs.Riabc272.Restriction
public import CriticalCollapse.Proofs.Riabc272.Uniform

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Ri211 GarfExact Geom LocRi191 Gcc258

/-- Graph node RIA-BC, proved existence/estimate clauses: one global C² solution simultaneously satisfies the
full centre data, the three original one-half bootstrap bounds, exact C_E
and C_gamma estimates, all explicit-C_0 radius bounds and the preliminary
radius/derivative comparisons. The source threshold is positive and
continuous. Restriction compatibility, the exact source lapse/gamma comparisons,
artificial-cone reduction, exhaustion and compact-parameter uniformity are
all stated directly. No proof-step premise or result-bundle definition is used. -/
theorem riaBc {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K) :
    0 < bootstrapThreshold Λ (c^2) K ∧
    ContinuousOn (fun p : ℝ × ℝ => bootstrapThreshold Λ p.1 p.2)
      {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} ∧
    (∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ ∧
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ ∧
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω' r' φ' →
        (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r' p) →
        (∀ t, (t,t) ∈ regionK (c^2) K uIn → r' (t,t) = 0 ∧
          partialV (regionK (c^2) K uIn) r' (t,t) = 1/2 ∧ Ω' (t,t) = 1 ∧
          φ' (t,t) = phiCenterLog c t) →
        EqOn Ω Ω' (regionK (c^2) K uIn) ∧ EqOn r r' (regionK (c^2) K uIn) ∧
          EqOn φ φ' (regionK (c^2) K uIn)) ∧
      (∀ uIn', uIn ≤ uIn' → uIn' < 0 → ∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn') Ω' r' φ' →
        (∀ p ∈ regionK (c^2) K uIn', p.1 < p.2 → 0 < r' p) →
        (∀ t, (t,t) ∈ regionK (c^2) K uIn' → r' (t,t) = 0 ∧
          partialV (regionK (c^2) K uIn') r' (t,t) = 1/2 ∧ Ω' (t,t) = 1 ∧
          φ' (t,t) = phiCenterLog c t) →
        EqOn Ω Ω' (regionK (c^2) K uIn') ∧ EqOn r r' (regionK (c^2) K uIn') ∧
          EqOn φ φ' (regionK (c^2) K uIn')) ∧
      (∀ p ∈ regionK (c^2) K uIn,
        energy (regionK (c^2) K uIn) (fun q => φ q-phi c q) p ≤
          (1/2)*(r p*|p.1|^((1-c^2)*(3+2*c^2)/2)) ∧
        |Real.log (Ω p/partialV (regionK (c^2) K uIn) r p)-Real.log (gamma c p)| ≤
          (1/2)*|p.1|^((2-c^2*(c^2+1))/2) ∧
        |partialV (regionK (c^2) K uIn) r p-1/2| ≤ (1/2)*|p.1|^((2-c^2*(c^2+1))/2) ∧
        energy (regionK (c^2) K uIn) (fun q => φ q-phi c q) p ≤
          energyConstant Λ (c^2) K*(r p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) ∧
        |Real.log (Ω p/partialV (regionK (c^2) K uIn) r p)-Real.log (gamma c p)| ≤
          gammaConstant Λ (c^2) K*|p.1|^(2-c^2*(c^2+1)) ∧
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
          min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) ∧
        |Ω p/partialV (regionK (c^2) K uIn) r p-gamma c p| ≤
        |p.1|^((2-c^2*(c^2+1))/2)*gamma c p ∧
      Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2)*(|p.1|/|p.2|)^(c^2) ≤ Ω p/partialV (regionK (c^2) K uIn) r p ∧
      Ω p/partialV (regionK (c^2) K uIn) r p ≤ 2*Real.exp (1/2)*(|p.1|/|p.2|)^(c^2) ∧
      (1/4)*Real.exp (-(1/2:ℝ))*2*(4:ℝ)^(-2*c^2)*(|p.1|/|p.2|)^(c^2) ≤ Ω p ∧
      Ω p ≤ (3/2)*Real.exp (1/2)*(|p.1|/|p.2|)^(c^2) ∧
      |r p-radius p| ≤ ((p.2-p.1)/2)*|p.1|^((2-c^2*(c^2+1))/2) ∧
      |partialV (regionK (c^2) K uIn) r p-1/2| ≤
        radiusConstant Λ (c^2)*K^(-(c^2))*|p.1|^(2-c^2*(c^2+1)))) ∧
    (∀ s, uIn < s → s < 0 →
      ∃ η > 0, ∃ XL : ℝ → ℝ × ℝ × ℝ,
      ∃ d : BackwardDevelopment 2 Λ (kM uIn s (s+η)) (dataM uIn s (s+η))
        centerLine (phiCenterLog c)
        (fun p => Real.exp (mixedDatum s (phiCenterLog c) XL p).2.1)
        (fun p => (mixedDatum s (phiCenterLog c) XL p).1)
        (fun p => (mixedDatum s (phiCenterLog c) XL p).2.2),
        IsMaximalBackwardDevelopment d ∧
        (∃ Ω r φ : ℝ × ℝ → ℝ, MixedData 2 Λ uIn s (s+η) η (phiCenterLog c) XL Ω r φ) ∧
        IsCompact (regionCut (c^2) K uIn s) ∧
        IsBPast (kM uIn s (s+η)) (regionCut (c^2) K uIn s) ∧
        HasCenterData d.domain (phiCenterLog c) d.lapse d.radius d.scalar ∧
        d.domain ⊆ D0 ∧ regionCut (c^2) K uIn s ⊆ d.domain ∧
        ∀ i, ∀ p ∈ regionCut (c^2) K uIn s,
          bootstrapQ c d.domain d.lapse d.radius d.scalar i p ≤ 1/2) ∧
    (∀ p ∈ regionK (c^2) K uIn,
      ∃ s ∈ Ico (uIn/2) 0, p.2 < s ∧ p ∈ regionCut (c^2) K uIn s) ∧
    (∀ S : Set (ℝ × ℝ), IsCompact S →
      S ⊆ {p | 3/4 ≤ p.1 ∧ p.1 < 1 ∧ 0 < p.2} →
      ∃ C > 0, ∃ U > 0, ∀ p ∈ S,
        radiusConstant Λ p.1 ≤ C ∧ energyConstant Λ p.1 p.2 ≤ C ∧
        gammaConstant Λ p.1 p.2 ≤ C ∧ U ≤ bootstrapThreshold Λ p.1 p.2) := by
  refine ⟨riaBc_threshold_positive hΛ hc hc1 hK,riaBc_threshold_continuous hΛ,?_,?_,?_,?_⟩
  · obtain ⟨Ω,r,φ,hs,hpos,hcentre,hu⟩ := riaBc_exists_unique hΛ hc hc1 hK huIn hcut
    have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
    have hA := riaBc_global_bootstrap hΛ hc hc1 hK huIn hcut hs hpos hcentre
    have hE := riaBc_global_bounds hΛ hc hc1 hK huIn hcut hs hpos hcentre
    have hγ := riaBc_global_gamma hΛ hc hc1 hK huIn hcut hs hpos hcentre
    have hR := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
    have hC := riaBc_global_comparisons hΛ hc hc1 hK huIn hcut hs hpos hcentre
    refine ⟨Ω,r,φ,hs,hdata,hpos,hu,?_,?_⟩
    · intro uIn' hle hu' Ω' r' φ' hs' hpos' hcentre'
      have habs : |uIn'| ≤ |uIn| := by
        rw [abs_of_neg hu',abs_of_neg huIn]
        linarith
      exact riaBc_restriction hΛ hc hc1 hK hu' hle (habs.trans hcut)
        hs hs' hpos hpos' hcentre hcentre' 
    · intro p hp
      rcases hR p hp with ⟨a,b,d,e,f,g,h,i,j⟩
      exact ⟨(hA p hp).1,(hA p hp).2.1,(hA p hp).2.2,(hE p hp).2.1,hγ p hp,
        a,b,d,e,f,g,h,i,j,hC p hp⟩
  · intro s hus hs
    exact riaBc_artificialCut hΛ hc hc1 hK hus hs hcut
  · intro p hp
    exact riaBc_cut_exhausts hK huIn hp
  · intro S hSc hS
    exact riaBc_uniformConstants hΛ hSc hS

end CriticalCollapse.Riabc272
