module

public import CriticalCollapse.Proofs.Riabc272.Cut
public import CriticalCollapse.Proofs.Riabc272.RegionRegular
public import CriticalCollapse.Proofs.Riabc272.Uniqueness

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Filter Topology Geom LocRi191 Gcc258 Ri211 CentreExt

/-- Graph node RIA-BC, existence and uniqueness:
assemble the compact-cutoff solutions into one classical C² solution on the
whole general-K Region I. It is positive off Gamma, takes the prescribed
centre-normalized data, and is unique among source C² solutions with these
data. No solution or bootstrap-improvement premise is imposed. -/
theorem riaBc_exists_unique {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ ∧
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) ∧
      (∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
        φ (t,t) = phiCenterLog c t) ∧
      ∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω' r' φ' →
        (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r' p) →
        (∀ t, (t,t) ∈ regionK (c^2) K uIn → r' (t,t) = 0 ∧
          partialV (regionK (c^2) K uIn) r' (t,t) = 1/2 ∧ Ω' (t,t) = 1 ∧
          φ' (t,t) = phiCenterLog c t) →
        EqOn Ω Ω' (regionK (c^2) K uIn) ∧ EqOn r r' (regionK (c^2) K uIn) ∧
          EqOn φ φ' (regionK (c^2) K uIn) := by
  classical
  let I := {s : ℝ // uIn < s ∧ s < 0}
  let R := regionK (c^2) K uIn
  have hex (i : I) := riaBc_cut (c := c) hΛ hc hc1 hK i.property.1 i.property.2 hcut
  choose η hη XL d hm hcD hD0 hPD hq using hex
  have hselect (p : ℝ × ℝ) (hp : p ∈ R) :
      ∃ i : I, p ∈ regionCut (c^2) K uIn i ∧ p.2 < i := by
    obtain ⟨s,hs,hps,hpS⟩ := riaBc_cut_exhausts hK huIn hp
    exact ⟨⟨s,by constructor <;> linarith [hs.1,hs.2]⟩,hpS,hps⟩
  let i₀ : I := ⟨uIn/2,by constructor <;> linarith⟩
  let idx := fun p => if hp : p ∈ R then Classical.choose (hselect p hp) else i₀
  have hidx (p : ℝ × ℝ) (hp : p ∈ R) : p ∈ regionCut (c^2) K uIn (idx p) := by
    dsimp only [idx]
    rw [dite_eq_left hp]
    exact (Classical.choose_spec (hselect p hp)).1
  let Ω := fun p => (d (idx p)).lapse p
  let r := fun p => (d (idx p)).radius p
  let φ := fun p => (d (idx p)).scalar p
  have htri (i : I) {p : ℝ × ℝ} (hp : p ∈ regionCut (c^2) K uIn i) :
      centreTriangle p.1 p.2 ⊆ (d i).domain := by
    intro z hz
    exact hPD i ⟨riaEs_region_triangle (sq_nonneg c) hK hp.1 hz,hz.2.2.trans hp.2⟩
  have hagree (i j : I) {p : ℝ × ℝ}
      (hi : p ∈ regionCut (c^2) K uIn i) (hj : p ∈ regionCut (c^2) K uIn j) :
      (d i).lapse p = (d j).lapse p ∧ (d i).radius p = (d j).radius p ∧
        (d i).scalar p = (d j).scalar p := by
    exact gtContC_compareAt hΛ (d i).solution (d j).solution hi.1.2.2.1
      (htri i hi) (htri j hj)
      (fun z hz hlt => (d i).positive z hz hlt.ne)
      (fun z hz hlt => (d j).positive z hz hlt.ne)
      (fun t ht => (d i).centre (t,t) ⟨htri i hi ⟨ht.1,le_rfl,ht.2⟩,rfl⟩)
      (fun t ht => (d j).centre (t,t) ⟨htri j hj ⟨ht.1,le_rfl,ht.2⟩,rfl⟩)
  have hfields (i : I) : EqOn Ω (d i).lapse (regionCut (c^2) K uIn i) ∧
      EqOn r (d i).radius (regionCut (c^2) K uIn i) ∧
      EqOn φ (d i).scalar (regionCut (c^2) K uIn i) := by
    exact ⟨fun p hp => (hagree (idx p) i (hidx p hp.1) hp).1,
      fun p hp => (hagree (idx p) i (hidx p hp.1) hp).2.1,
      fun p hp => (hagree (idx p) i (hidx p hp.1) hp).2.2⟩
  have hR : UniqueDiffOn ℝ R := riaBc_region_uniqueDiff (sq_nonneg c) hK huIn
    (riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut)
  have hlocal (p : ℝ × ℝ) (hp : p ∈ R) :
      ∃ (i : I) (S : Set (ℝ × ℝ)), p ∈ S ∧ S ⊆ R ∧
        S ⊆ regionCut (c^2) K uIn i ∧ UniqueDiffOn ℝ S ∧ S =ᶠ[𝓝 p] R := by
    obtain ⟨i,hi,hpi⟩ := hselect p hp
    let O : Set (ℝ × ℝ) := {z | z.2 < (i:ℝ)}
    have ho : IsOpen O := isOpen_lt continuous_snd continuous_const
    refine ⟨i,R ∩ O,⟨hp,hpi⟩,inter_subset_left,fun z hz => ⟨hz.1,(show z.2 < (i:ℝ) from hz.2).le⟩,
      hR.inter ho,?_⟩
    filter_upwards [ho.mem_nhds hpi] with z hz
    exact propext ⟨fun hz' => hz'.1,fun hz' => ⟨hz',hz⟩⟩
  have hsol : IsDoubleNullSolution 2 Λ R Ω r φ := by
    apply doubleNullSolution_of_local_models (by norm_num) hR
    intro p hp
    obtain ⟨i,S,hpS,hSR,hSP,hS,hg⟩ := hlocal p hp
    refine ⟨S,(d i).lapse,(d i).radius,(d i).scalar,hpS,
      Model2.isDoubleNullSolution_mono (d i).solution (hSP.trans (hPD i)) hS,hg,
      (hfields i).1.mono hSP,(hfields i).2.1.mono hSP,(hfields i).2.2.mono hSP⟩
  have hpositive : ∀ p ∈ R, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    exact (d (idx p)).positive p (hPD _ (hidx p hp)) hlt.ne
  have hcentre : ∀ t, (t,t) ∈ R → r (t,t) = 0 ∧ partialV R r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    obtain ⟨i,S,hpS,hSR,hSP,hS,hg⟩ := hlocal (t,t) ht
    have hpD := hPD i (hSP hpS)
    have hcs := (d i).centre (t,t) ⟨hpD,rfl⟩
    have he := hfields i
    refine ⟨(he.2.1 (hSP hpS)).trans hcs.1,?_,
      (he.1 (hSP hpS)).trans hcs.2.2.1,(he.2.2 (hSP hpS)).trans hcs.2.2.2⟩
    have h1 := Model2.partialV_subset hSR hS hpS
      (hsol.2.2.2.1.differentiableOn (by norm_num) _ ht)
    have h2 := DoubleNull.partialV_congr (he.2.1.mono hSP) hpS
    have h3 := Model2.partialV_subset (hSP.trans (hPD i)) hS hpS
      ((d i).solution.2.2.2.1.differentiableOn (by norm_num) _ hpD)
    exact h1.symm.trans (h2.trans (h3.trans hcs.2.1))
  refine ⟨Ω,r,φ,hsol,hpositive,hcentre,?_⟩
  intro Ω' r' φ' hs' hp' hc'
  exact riaBc_unique hΛ hK hsol hs' hpositive hp' hcentre hc'

end CriticalCollapse.Riabc272
