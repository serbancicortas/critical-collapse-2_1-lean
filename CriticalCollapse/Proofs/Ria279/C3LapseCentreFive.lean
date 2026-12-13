module

public import CriticalCollapse.Proofs.Ria279.LapseSecondCentre
public import CriticalCollapse.Proofs.Ria279.LapseCentreFive
public import CriticalCollapse.Proofs.Ria279.LapseCommute

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3LAPSE, Q_v=0 on Gamma (RI-GAPS-B L347–351):
the scalar two-jets and the first lapse centre jet cancel every term
of the differentiated wave source. -/
theorem ribC3lapse_waveCentre_first {Λ c K C uIn : ℝ}
    (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hrr : ∀ p ∈ regionK (c^2) K uIn, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn)) :
    let D := regionK (c^2) K uIn
    ∀ t, (t,t) ∈ D → partialV D (partialU D (partialV D (logLapseError Ω c))) (t,t) = 0 := by
  intro D
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hjets := regionI_scalarJets_of_p1 hK huIn hP1 hs hdata
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  intro t ht
  obtain ⟨a,b,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 (t,t) ht
  have hcl : (t,t) ∈ closure (interior D) :=
    (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hpT)
  have hh := ribLapse2_waveDerivative (c := c) hs hD0 hφ3 ht hcl
  dsimp only at hh
  rw [(hjets.1 t ht).1,(hjets.1 t ht).2.1,(hjets.1 t ht).2.2.2,hjets.2 t ht,
    (hΓ t ht).2.2.2.1] at hh
  simpa only [zero_mul,mul_zero,add_zero,neg_zero] using hh

/-- Graph node RIB-C3LAPSE, third log-lapse error on Gamma
(RI-GAPS-B L347–351): differentiate the constant second centre value
along Gamma and use Q_v=0. Qualitative C3 lapse is explicit in this
intermediate, and is supplied by landed smoothness in the frozen parent. -/
theorem ribC3lapse_centre_third {Λ c K C uIn : ℝ}
    (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hrr : ∀ p ∈ regionK (c^2) K uIn, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ3 : ContDiffOn ℝ 3 Ω (regionK (c^2) K uIn)) :
    let D := regionK (c^2) K uIn
    ∀ t, (t,t) ∈ D → partialV D (partialV D (partialV D (logLapseError Ω c))) (t,t) = 0 := by
  intro D
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 3 (by norm_num)) hD0 hs.2.1
  have hlog3 : ContDiffOn ℝ 3 (logLapseError Ω c) D :=
    (hΩ3.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne'))
  have hL1 := contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hlog3 hs.2.1) hs.2.1
  have Z := ribLapse2_centre_source hK hC huIn hP1 hs hΓ hrr
  have QZ := ribC3lapse_waveCentre_first hK hC huIn hP1 hs hΓ hrr hφ3
  intro t ht
  obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1
    (show t ∈ Ico uIn 0 from ⟨ht.1,ht.2.1⟩)
  have hd (s : ℝ) (hsI : s ∈ Icc t b) : (s,s) ∈ D := by
    simpa using htube s hsI 0 ⟨le_rfl,hh.le⟩
  have hdg : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} t :=
    (uniqueDiffOn_Icc htb t ⟨le_rfl,htb.le⟩).mono hd
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hL1.differentiableOn (by norm_num) (t,t) ht) Z hdg (hs.2.1 _ ht) ht
  obtain ⟨a,b0,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 (t,t) ht
  have hcl : (t,t) ∈ closure (interior D) :=
    (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hpT)
  have he := ribLapse2_commute_third5 hs.2.1 hlog3 ht hcl
  rw [he,QZ t ht] at htan
  simpa only [zero_add] using htan

end CriticalCollapse.Ria279
