module

public import CriticalCollapse.Proofs.Fs224.CentreReduction
public import CriticalCollapse.Proofs.Cext280.Main
public import CriticalCollapse.Proofs.Cxo269.Extension
public import CriticalCollapse.Proofs.LocPos.DataMass
public import CriticalCollapse.Proofs.YClass.Y1

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set Mg155

/-- Graph node GT-CT-CEXT-O, top-vertex exclusion consumed by
MG-THM/route-direct-endpoint: the repaired
extension is proper, so a development satisfying the source punctured
triangle and K bounds cannot be maximal. -/
theorem mgThm_top_notMaximal {Λ R α M K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (hd : YClass.MemY α R d) (hdNorm : YClass.yNorm α R d ≤ M)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : CextO.topVertex R ∉ D) (hfill : CextO.puncturedTriangle R ⊆ D)
    (hK : ∀ p ∈ CextO.puncturedTriangle R,
      |partialU D φ p|+|partialV D φ p| ≤ K ∧
      K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
      K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
      K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K) :
    ¬IsMaximalDevelopment 2 Λ R d D Ω r φ := by
  obtain ⟨Ω',r',φ',eΩ,er,eφ,hdev',_⟩ := Cxo269.gtCtCextO Λ R α M K d D Ω r φ
    hΛ hα hdev.1 (YClass.yNorm_nonneg.trans hdNorm) hd hdNorm hdev ho hfill hK
  intro hmax
  have he := hmax.2 (domainOfDependence R) Ω' r' φ' hdev'
    hdev.2.1 eΩ.symm er.symm eφ.symm
  have hoT : CextO.topVertex R ∈ domainOfDependence R :=
    ⟨by dsimp [CextO.topVertex]; linarith only [hdev.1], le_rfl, le_rfl⟩
  exact ho (he ▸ hoT)


/-- Graph node MG-THM: the source
K-bounds predecessor excludes every first missing centre point, including
the top vertex, and yields inclusion and all sign and mass clauses. -/
theorem mgThm_of_kBounds {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (MG_THM_K_bounds : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ →
      (a,a) ∉ D → deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ p ∈ deltaP a,
        |partialU D φ p| + |partialV D φ p| ≤ K ∧
        K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
        K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
        K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K) :
    {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D ∧
      ∀ p ∈ {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀},
        0 < partialV D r p ∧ partialU D r p < 0 ∧
        0 ≤ hawkingMass Λ D Ω r p ∧
        hawkingMass Λ D Ω r p ≤ Elem.dataMass Λ R d ρ₀ := by
  have hinc : {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D := by
    intro q hq
    by_contra hqD
    have hne : ((domainOfDependence R \ D) ∩
        {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}).Nonempty := ⟨q,⟨hq.1,hqD⟩,hq.2⟩
    obtain ⟨a,vp,haFirst,hvFirst⟩ :=
      (Geom.mgFirst_lexFirstSingularity hmax.1 hρ.1 hρ.2 hne).1
    have ha := ((Geom.mgFirst_lexFirstSingularity hmax.1 hρ.1 hρ.2 hne).2
      a vp haFirst hvFirst).1
    obtain ⟨_,_,ho,hfill,haρ,_⟩ :=
      Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
    obtain ⟨K,_hK,hb⟩ := MG_THM_K_bounds a ha haρ ho hfill
    have hY : YClass.MemY (3/4) R d := YClass.gtCtY1_c3_mem hd _ (by norm_num)
    have haR : a ≤ 2 * R := haρ.trans (by linarith only [hρ.2])
    rcases lt_or_eq_of_le haR with haR | haR
    · have heq : CentreExt.centreTriangle 0 a \ {(a,a)} = deltaP a := by
        ext p
        simp only [CentreExt.centreTriangle,deltaP,mem_sdiff,mem_ofPred_eq]
      have hfill' : CentreExt.centreTriangle 0 a \ {(a,a)} ⊆ D := by
        rw [heq]; exact fun _ hp => (hfill hp).1
      have hbounds : BdBondi.LowerBounds K (CentreExt.centreTriangle 0 a \ {(a,a)}) D Ω r φ := by
        refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
        all_goals intro p hp; rw [heq] at hp
        · exact (hb p hp).1
        · exact (hb p hp).2.1
        · exact (hb p hp).2.2.1
        · exact (hb p hp).2.2.2.1
        · exact (hb p hp).2.2.2.2.1
        · exact (hb p hp).2.2.2.2.2.1
        · exact (hb p hp).2.2.2.2.2.2
      exact (Cext280.gtCtCext hΛ (by norm_num) ha haR hmax.1 hY ho hfill' hbounds).2 hmax
    · have heq : CextO.puncturedTriangle R = deltaP a := by
        rw [haR]
        rfl
      have ho' : CextO.topVertex R ∉ D := by simpa only [CextO.topVertex,haR] using ho
      have hfill' : CextO.puncturedTriangle R ⊆ D := by
        rw [heq]; exact fun _ hp => (hfill hp).1
      have hb' : ∀ p ∈ CextO.puncturedTriangle R,
          |partialU D φ p| + |partialV D φ p| ≤ K ∧
          K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧ K⁻¹ ≤ partialV D r p ∧
          partialV D r p ≤ K ∧ K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K := by
        rw [heq]; exact hb
      exact mgThm_top_notMaximal hΛ (by norm_num) hY le_rfl
        hmax.1 ho' hfill' hb' hmax
  refine ⟨hinc,fun p hp => ?_⟩
  have hh := (mgReg_regularRegion hΛ hmax.1 hρ hm).2.2 p (hinc hp) hp.2
  exact ⟨hh.1,hh.2.1,hh.2.2.1,by linarith only [hh.2.2.2]⟩

/-- Graph node MG-THM#interior: first singularity
exclusion on a strict cutoff, conditional only on the K-bounds predecessor. -/
theorem mgThm_interior_of_inputs {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (MG_THM_K_bounds : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ →
      (a,a) ∉ D → deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ p ∈ deltaP a,
        |partialU D φ p| + |partialV D φ p| ≤ K ∧
        K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
        K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
        K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K)
    (_hinterior : ρ₀ < R) :
    {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D :=
  (mgThm_of_kBounds hΛ hd hρ hm hmax MG_THM_K_bounds).1

/-- Graph node MG-THM/route-direct-endpoint:
the direct top-vertex route fills the whole finite triangle. -/
theorem mgThm_route_direct_endpoint_of_inputs {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (MG_THM_K_bounds : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ →
      (a,a) ∉ D → deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ p ∈ deltaP a,
        |partialU D φ p| + |partialV D φ p| ≤ K ∧
        K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
        K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
        K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K)
    (hendpoint : ρ₀ = R) : domainOfDependence R ⊆ D := by
  intro p hp
  exact (mgThm_of_kBounds hΛ hd hρ hm hmax MG_THM_K_bounds).1
    ⟨hp,by simpa only [hendpoint] using hp.2.2⟩

end CriticalCollapse.Mgapp295
