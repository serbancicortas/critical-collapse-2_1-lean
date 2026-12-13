module

public import CriticalCollapse.Proofs.Ria279.ImprovedLapse

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i, higher-estimate input step
(arXiv v1 L.1125–1131,L1114,L1121–1128): a uniform cutoff supplies every
H/U-star/P1 input, including qualitative third lapse regularity, from
the frozen solution and centre data. Constants precede initial time. -/
theorem regionI_higherSourceInputs (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
    let C0 := max 3 (radiusConstant Λ (c^2))
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
    HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
    let D := regionK (c^2) K uIn
    IsDoubleNullSolution 2 Λ D Ω r φ ∧ |uIn| ≤ 1 ∧
    C0*epsilonK (c^2) K uIn ≤ 1/64 ∧ K*|uIn|^(c^2+1) < 1 ∧
    ContDiffOn ℝ 3 Ω D ∧ ContDiffOn ℝ 3 φ D ∧
    (∀ t, (t,t) ∈ D → r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV D Ω (t,t) = 0 ∧ φ (t,t) = phiCenterLog c t) ∧
    (∀ p ∈ D, |partialV D r p-1/2| ≤ C0*(r p)^2*(|p.1|/|p.2|)^(c^2)) ∧
    (∀ p ∈ D, |partialU D r p+1/2| ≤ C0*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|)) ∧
    (∀ p ∈ D, |r p-radius p| ≤ C0*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) ∧
    (∀ p ∈ D, Ω p ≤ C0*(|p.1|/|p.2|)^(c^2)) := by
  intro K C0
  have hd : 0 < c^2 := by linarith only [hc]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hC03 : 3 ≤ C0 := le_max_left _ _
  have hC0 : 1 ≤ C0 := by linarith only [hC03]
  have hC0pos : 0 < C0 := by linarith only [hC03]
  have hRC : radiusConstant Λ (c^2) ≤ C0 := le_max_right _ _
  obtain ⟨US,hUS,hSmall⟩ := improveA1_radius_cutoff C0 K (c^2) hC0pos.le hK (sq_nonneg c) hc1
  let U := min (min (bootstrapThreshold Λ (c^2) K) US) 1
  have hU : 0 < U := lt_min (lt_min (riaBc_threshold_positive hΛ hc hc1 hK) hUS) zero_lt_one
  refine ⟨U,hU,?_⟩
  intro uIn huIn Ω r φ hs hdata
  let D := regionI c Λ uIn
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK hd
  change IsDoubleNullSolution 2 Λ D Ω r φ at hs
  change HasCenterData D (phiCenterLog c) Ω r φ at hdata
  rw [heD] at hs hdata
  let G := regionK (c^2) K uIn
  have hD0 : G ⊆ D0 := regionK_subset_D0 hK
  have huabs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := huabs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsmall : C0*epsilonK (c^2) K uIn ≤ 1/64 := hSmall uIn
    ⟨by have hh := (min_le_left (min (bootstrapThreshold Λ (c^2) K) US) 1).trans (min_le_right _ _); linarith only [huIn.1,hh],huIn.2⟩
  have hpos : ∀ p ∈ G, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1 (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ G → r (t,t) = 0 ∧ partialV G r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  obtain ⟨hφ3,_hjets,_hjetUV⟩ := regionI_scalarJets hΛ hc hc1 hK huIn.2 hcut hs hdata
  have hRad := riaBc_global_radius_errors hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hGeo := rr63aC1_source_geometry hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hpR : ∀ p ∈ G, |partialV G r p-1/2| ≤ C0*(r p)^2*(|p.1|/|p.2|)^(c^2) := by
    intro p hp
    have hh := (hRad p hp).2.2.2.2.2.2.1
    have hm := mul_le_mul_of_nonneg_right hRC (show 0 ≤ (r p)^2*(|p.1|/|p.2|)^(c^2) by positivity)
    nlinarith only [hh,hm]
  have hqR : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C0*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) := by
    intro p hp
    have hr := (hdata.1 p hp).1
    exact ((hRad p hp).2.2.2.2.2.2.2.1).trans (mul_le_mul_of_nonneg_right hRC (by positivity))
  have hrrR : ∀ p ∈ G, |r p-radius p| ≤
      C0*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) := by
    intro p hp
    have hr := (hdata.1 p hp).1
    exact ((hRad p hp).2.2.2.2.2.2.2.2).trans (mul_le_mul_of_nonneg_right hRC (by positivity))
  have hΩR : ∀ p ∈ G, Ω p ≤ C0*(|p.1|/|p.2|)^(c^2) := by
    intro p hp
    exact ((hGeo p hp).2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right hC03 (Real.rpow_nonneg (by positivity) _))
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn.2 hcut
  have hΓ : ∀ t, (t,t) ∈ G → r (t,t) = 0 ∧ partialV G r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV G Ω (t,t) = 0 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.2.2.2.2.2,hh.2.1⟩
  have hΩ3 : ContDiffOn ℝ 3 Ω G :=
    (regionI_jetsAndSmoothness hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre).1.of_le (by norm_num)
  exact ⟨hs,huabs.trans (min_le_right _ _),hsmall,hP1,hΩ3,hφ3,hΓ,hpR,hqR,hrrR,hΩR⟩

end CriticalCollapse.Ria279
