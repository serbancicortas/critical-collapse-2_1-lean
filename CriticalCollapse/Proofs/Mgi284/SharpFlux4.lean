module

public import CriticalCollapse.Proofs.Mgi284.SharpRebase
public import CriticalCollapse.Proofs.Mgi284.H2FiniteModel

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: boundedness of
the complete H2 energy on a later cone extends to an earlier cone. Compact-prefix
energy controls the prefix flux; rebasing identifies the remaining slice-plus-flux
energy with the inherited H2 carrier. -/
theorem mgPsiPrime_h2_family_rebase_bdd4 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ u₀ u₂ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hu : u₀ ∈ Ico 0 a) (hu₂ : u₂ ∈ Ico 0 a) (h02 : u₀ ≤ u₂)
    (htail : BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy (bondiImage D r a)
      (bondiW D r φ a) (bondiGamBar D r a) (uB D r u₂)
      (fun s label => generatorRadius hd hDp hv hu₂ s label) p.1 p.2) ''
      (⋃ t ∈ Ico u₂ a, mgH2TruncationFamily (uB D r u₂) (uB D r t)
        (r (u₂,a)) (generatorEndTime D r u₂ a)))) :
    BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy (bondiImage D r a)
      (bondiW D r φ a) (bondiGamBar D r a) (uB D r u₀)
      (fun s label => generatorRadius hd hDp hv hu s label) p.1 p.2) ''
      (⋃ t ∈ Ico u₀ a, mgH2TruncationFamily (uB D r u₀) (uB D r t)
        (r (u₀,a)) (generatorEndTime D r u₀ a))) := by
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let rad0 := fun s label => generatorRadius hd hDp hv hu s label
  let rad2 := fun s label => generatorRadius hd hDp hv hu₂ s label
  let s0 := uB D r u₀
  let s2 := uB D r u₂
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hz0 : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
  have hrs : 0 < r (u₀,a) := by
    simpa only [hz0] using radius_slice_strictMono hd hDp hv hu ⟨le_rfl,hu.2.le⟩ ⟨hu.2.le,le_rfl⟩ hu.2
  have houter : u₂ ≤ generatorV hd hDp hv hu (r (u₀,a)) ⟨hrs.le,le_rfl⟩ := by
    rw [generatorV_outer hd hDp hv hu]; exact hu₂.2.le
  obtain ⟨C,hC⟩ := mgH2_supEnergy_finite_model hΛ hd hρ₀ hm hDp hv ha2 hu
    (show r (u₀,a) ∈ Ioc 0 (r (u₀,a)) from ⟨hrs,le_rfl⟩) h02 hu₂.2 houter
  obtain ⟨M,hM⟩ := htail
  refine ⟨max 0 C + max 0 M,?_⟩
  rintro _ ⟨⟨s,label⟩,hp,rfl⟩
  obtain ⟨u₁,hu₁,hp⟩ := mem_iUnion₂.mp hp
  rcases hp with ⟨⟨hs,hl⟩,hend⟩
  change s ∈ Icc s0 (uB D r u₁) at hs
  change label ∈ Icc 0 (r (u₀,a)) at hl
  change s ≤ generatorEndTime D r u₀ a label at hend
  obtain ⟨t,ht,hts⟩ := uB_exists_time hd hΛ hDp hv hu hu₁.1 hu₁.2 hs
  have hta : t < a := ht.2.trans_lt hu₁.2
  by_cases ht₂ : t ≤ u₂
  · have hs2 : s ≤ s2 := by
      rw [← hts]; exact hmono.monotoneOn ⟨hu.1.trans ht.1,hta.le⟩ ⟨hu₂.1,hu₂.2.le⟩ ht₂
    have hpref : (s,label) ∈ mgH2TruncationFamily s0 s2 (r (u₀,a)) (generatorEndTime D r u₀ a) :=
      ⟨⟨⟨hs.1,hs2⟩,hl⟩,hend⟩
    have hh := hC ⟨(s,label),hpref,rfl⟩
    exact hh.trans ((le_max_right 0 C).trans (le_add_of_nonneg_right (le_max_left 0 M)))
  · have h2t : u₂ < t := lt_of_not_ge ht₂
    let v := sliceInverse r u₀ a label
    have hV := sliceInverse_spec hd hDp hv hu hl
    have htv : t ≤ v := by
      apply (hmono.le_iff_le ⟨hu.1.trans ht.1,hta.le⟩ ⟨hu.1.trans hV.1.1,hV.1.2⟩).mp
      rw [hts]; exact hend
    have h2v : u₂ < v := h2t.trans_le htv
    have hr2 : r (u₂,v) ∈ Ioc 0 (r (u₂,a)) := by
      have hz2 : r (u₂,u₂) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu₂ ⟨le_rfl,hu₂.2.le⟩)).2.mpr rfl
      have hvI : v ∈ Icc u₂ a := ⟨h2v.le,hV.1.2⟩
      refine ⟨?_,(radius_slice_strictMono hd hDp hv hu₂).monotoneOn hvI ⟨hu₂.2.le,le_rfl⟩ hV.1.2⟩
      simpa only [hz2] using radius_slice_strictMono hd hDp hv hu₂ ⟨le_rfl,hu₂.2.le⟩ hvI h2v
    have hs2t : s2 ≤ s := by
      rw [← hts]; exact hmono.monotoneOn ⟨hu₂.1,hu₂.2.le⟩ ⟨hu.1.trans ht.1,hta.le⟩ h2t.le
    have hpref : (s2,label) ∈ mgH2TruncationFamily s0 s2 (r (u₀,a)) (generatorEndTime D r u₀ a) :=
      ⟨⟨⟨hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu₂.1,hu₂.2.le⟩ h02,le_rfl⟩,hl⟩,hs2t.trans hend⟩
    have hpre := hC ⟨(s2,label),hpref,rfl⟩
    have hrad2 : rad0 s2 label = r (u₂,v) := by
      rw [← hV.2]
      exact mgPsiPrime_generator_fixedV hΛ hd hDp hv hu ⟨h02,hu₂.2⟩ h2v.le hV.1.2
    have hpreslice : 0 ≤ ∫ y in (0 : ℝ)..rad0 s2 label, y * partialV U w (s2,y) ^ 2 :=
      intervalIntegral.integral_nonneg (hrad2.symm ▸ hr2.1.le) (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
    have hpreflux : (∫ z in s0..s2, 2 * rad0 z label * nullDerivative U gb w (z,rad0 z label) ^ 2) ≤ C := by
      change (∫ y in (0 : ℝ)..rad0 s2 label, y * partialV U w (s2,y) ^ 2) + _ ≤ C at hpre
      linarith only [hpre,hpreslice]
    have hnewV : generatorV hd hDp hv hu₂ (r (u₂,v)) ⟨hr2.1.le,hr2.2⟩ = v :=
      generatorV_radius hd hDp hv hu₂ ⟨h2v.le,hV.1.2⟩ ⟨hr2.1.le,hr2.2⟩
    have hnewEnd : uB D r t ≤ generatorEndTime D r u₂ a (r (u₂,v)) := by
      rw [generatorEndTime,← generatorV_eq_sliceInverse hd hDp hv hu₂ ⟨hr2.1.le,hr2.2⟩,hnewV]
      exact hmono.monotoneOn ⟨hu.1.trans ht.1,hta.le⟩ ⟨hu.1.trans hV.1.1,hV.1.2⟩ htv
    have hpnew : (uB D r t,r (u₂,v)) ∈ ⋃ t ∈ Ico u₂ a,
        mgH2TruncationFamily s2 (uB D r t) (r (u₂,a)) (generatorEndTime D r u₂ a) := by
      apply mem_iUnion₂.mpr
      exact ⟨t,⟨h2t.le,hta⟩,⟨⟨⟨by rw [hts]; exact hs2t,le_rfl⟩,⟨hr2.1.le,hr2.2⟩⟩,hnewEnd⟩⟩
    have htailbound := hM ⟨(uB D r t,r (u₂,v)),hpnew,rfl⟩
    have heq := mgPsiPrime_energy_rebase hΛ hd hρ₀ hm hDp hv ha2 hu hu₂ h02 ⟨h2t.le,hta⟩ htv hV.1.2 h2v
    have hlabel : r (u₀,v) = label := hV.2
    rw [hlabel,hts] at heq
    dsimp only at heq
    change mgH2TruncationEnergy U w gb s0 rad0 s label ≤ max 0 C + max 0 M
    rw [heq]
    rw [hts] at htailbound
    have hCM := add_le_add hpreflux htailbound
    exact hCM.trans (add_le_add (le_max_right 0 C) (le_max_right 0 M))

end CriticalCollapse.Mgi284
