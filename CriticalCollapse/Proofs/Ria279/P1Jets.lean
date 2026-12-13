module

public import CriticalCollapse.Proofs.Rij276.Jets
public import CriticalCollapse.Proofs.Rij276.SourceGeometry
public import CriticalCollapse.Proofs.Ria279.Bridge

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-JET, consumed scalar clauses (C2PHI-I L128–145):
P1 supplies the contained centre tube and the landed local-centre jet
comparison proves the scalar two-jets within Region I. This uses the
node's exact P1 hypothesis, with no bootstrap cutoff or global regularity
extension. It supplies the needed scalar clauses without Rie278/Jets. -/
theorem regionI_scalarJets_of_p1 {Λ c K uIn : ℝ}
    (hK : 0 < K) (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hdata : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ) :
    (∀ t, (t,t) ∈ regionK (c^2) K uIn →
      partialU (regionK (c^2) K uIn) (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn)
        (partialU (regionK (c^2) K uIn) (fun q => φ q-phi c q)) (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn)
        (partialV (regionK (c^2) K uIn) (fun q => φ q-phi c q)) (t,t) = 0) ∧
    (∀ t, (t,t) ∈ regionK (c^2) K uIn →
      partialU (regionK (c^2) K uIn)
        (partialV (regionK (c^2) K uIn) (fun q => φ q-phi c q)) (t,t) = 0) := by
  let D := regionK (c^2) K uIn
  let f := fun q => φ q-phi c q
  let g := fun q => φ q-garfinklePhi c q
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hpos : ∀ p ∈ D, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1 (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ D → r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  have hjets (t : ℝ) (ht : t ∈ Ico uIn 0) : ∀ i j : ℕ, i+j ≤ 2 →
      (partialU D)^[i] ((partialV D)^[j] g) (t,t) = 0 := by
    obtain ⟨b,h,htb,hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1 ht
    have hd (s : ℝ) (hsI : s ∈ Icc t b) : (s,s) ∈ D := by
      simpa using htube s hsI 0 ⟨le_rfl,hh.le⟩
    let C := LocexRi184.centreOfSolution hs htb hb hh htube
      (fun s hsI => (hcentre s (hd s hsI)).1)
      (fun s hsI => (hcentre s (hd s hsI)).2.1)
    have he := LocexRi184.riaJet_garfinkleDifferenceWithin C c hD0
      (fun s hsI => (hcentre s (hd s hsI)).2.2.2) hs.2.2.2.2.2.1
      (fun s hsI => (hcentre s (hd s hsI)).2.2.1)
      (fun p hp => (hs.2.2.2.2.2.2 p hp).2.2.2.2) (s := t) ⟨le_rfl,htb.le⟩
    exact he.2.1
  have he : EqOn g f D := by
    intro p hp
    dsimp only [g,f]
    rw [GarfProv.phi_eq c (hD0 hp)]
  have eU := GarfProv.eqOn_partialU he
  have eV := GarfProv.eqOn_partialV he
  have eUV := GarfProv.eqOn_partialU eV
  have eVV := GarfProv.eqOn_partialV eV
  have hUV (t : ℝ) (ht : (t,t) ∈ D) : partialU D (partialV D f) (t,t) = 0 := by
    rw [← eUV ht]
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using
      hjets t ⟨ht.1,ht.2.1⟩ 1 1 (by omega)
  have hf2 : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  refine ⟨?_,hUV⟩
  intro t ht
  have htI : t ∈ Ico uIn 0 := ⟨ht.1,ht.2.1⟩
  obtain ⟨a,b,hab,htT,hT⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 (t,t) ht
  have hcl := (closure_mono (interior_mono hT)) (mem_closure_interior_centreTriangle hab htT)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← eU ht]
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hjets t htI 1 0 (by omega)
  · rw [← eV ht]
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hjets t htI 0 1 (by omega)
  · rw [← partialU_partialV_comm hf2 hs.2.1 ht hcl]
    exact hUV t ht
  · rw [← eVV ht]
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using hjets t htI 0 2 (by omega)

end CriticalCollapse.Ria279
