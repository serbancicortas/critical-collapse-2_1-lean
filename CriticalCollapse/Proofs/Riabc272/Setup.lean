module

public import CriticalCollapse.Proofs.Riabc272.CentreData
public import CriticalCollapse.Proofs.Riabc272.SourceFunctionals
public import CriticalCollapse.Proofs.Gcc258.Root

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Geom LocRi191 Gcc258 Ri211 GarfExact CentreExt

/-- Graph node RIA-BC, artificial-cone maximal setup: bare logarithmic centre data produce a genuine mixed maximal
development, its full centre jets, and the continuous three-function family
on the compact backward-past target P_s. The whole-radius GG-SMR route is
used through riaBc_artificialCone; no bootstrap improvement is assumed. -/
theorem riaBc_cut_setup {k : ℕ} (hk : 2 ≤ k) {Λ c K uIn s : ℝ}
    (hΛ : Λ < 0) (hK : 0 < K) (hus : uIn < s) (hs : s < 0) :
    ∃ η > 0, ∃ XL : ℝ → ℝ × ℝ × ℝ,
      ∃ d : BackwardDevelopment k Λ (kM uIn s (s+η)) (dataM uIn s (s+η))
        centerLine (phiCenterLog c)
        (fun p => Real.exp (mixedDatum s (phiCenterLog c) XL p).2.1)
        (fun p => (mixedDatum s (phiCenterLog c) XL p).1)
        (fun p => (mixedDatum s (phiCenterLog c) XL p).2.2),
        IsMaximalBackwardDevelopment d ∧
        (∃ Ω r φ : ℝ × ℝ → ℝ, MixedData k Λ uIn s (s+η) η (phiCenterLog c) XL Ω r φ) ∧
        HasCenterData d.domain (phiCenterLog c) d.lapse d.radius d.scalar ∧
        d.domain ⊆ D0 ∧
        IsCompact (regionCut (c^2) K uIn s) ∧
        IsBPast (kM uIn s (s+η)) (regionCut (c^2) K uIn s) ∧
        ∀ i, ContinuousOn (bootstrapQ c d.domain d.lapse d.radius d.scalar i)
          (d.domain ∩ regionCut (c^2) K uIn s) := by
  obtain ⟨η,hη,hηsmall,_,Ω,r,φ,hdata⟩ := riaBc_artificialCone (c := c) hk hΛ hus hs
  let XL := fun v => (r (s,v),Real.log (Ω (s,v)),φ (s,v))
  obtain ⟨δ,hδ,_,aN,haN,_,e,he,d,hd,hed,_,_⟩ := gtContC hΛ hdata
  let h := min (δ/2) (η/2)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hδbound : h ≤ δ/2 := min_le_left _ _
  have hηbound : h ≤ η/2 := min_le_right _ _
  have htube : ∀ t ∈ Icc uIn s, ∀ z ∈ Icc 0 h, (t,t+z) ∈ d.domain := by
    intro t ht z hz
    apply hed
    rw [he]
    refine ⟨⟨ht.1,ht.2,by linarith [hz.1],by dsimp only; linarith only [ht.2,hz.2,hηbound,hη]⟩,?_⟩
    exact Or.inl (by dsimp only; linarith [hz.2])
  have hcenter := riaBc_hasCenterData d hus hs hh htube
  have hD0 : d.domain ⊆ D0 := by
    intro p hp
    have hpK := d.sub hp
    have hηs : η ≤ |s|/2 := hηsmall.trans (min_le_left _ _)
    rw [abs_of_neg hs] at hηs
    exact ⟨hpK.2.2.1,by linarith [hpK.2.2.2]⟩
  have hPc := riaBc_cut_compact (K := K) (uIn := uIn) (sq_nonneg c) hs
  have hP := riaBc_cut_past (uIn := uIn) (s := s) (sq_nonneg c) hK hη.le
  have hpast : ∀ p ∈ d.domain ∩ regionCut (c^2) K uIn s,
      centreTriangle p.1 p.2 ⊆ d.domain ∩ regionCut (c^2) K uIn s := by
    intro p hp q hq
    have hqP : q ∈ regionCut (c^2) K uIn s :=
      ⟨riaEs_region_triangle (sq_nonneg c) hK hp.2.1 hq,hq.2.2.trans hp.2.2⟩
    exact ⟨d.past.2 p hp.1 q (hP.1 hqP) ⟨hq.1,hq.2.2⟩,hqP⟩
  exact ⟨η,hη,XL,d,hd,⟨Ω,r,φ,hdata⟩,hcenter,hD0,hPc,hP,
    riaBc_functionals_continuous d.solution inter_subset_left hD0 hpast⟩

end CriticalCollapse.Riabc272
