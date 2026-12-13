module

public import CriticalCollapse.Proofs.Ria279.C3LapseFirstJetSix
public import CriticalCollapse.Proofs.Ria279.C3LapseCentreFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3LAPSE, B25 centre value (RI-GAPS-B L347–351):
the source-only C2 first jet permits differentiation of the constant second
centre jet. No third lapse regularity is assumed. -/
theorem ribC3lapse_centre_third_source6 {Λ c K C uIn : ℝ}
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
    :
    let D := regionK (c^2) K uIn
    ∀ t, (t,t) ∈ D → partialV D (partialV D (partialV D (logLapseError Ω c))) (t,t) = 0 := by
  intro D
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hL2 := ribC3lapse_firstJet_C2_source6 hK hC huIn hP1 hs hΓ hrr hφ3
  have hL1 := contDiffOn_partialV (n := 1) hL2 hs.2.1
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
  have he := partialU_partialV_comm hL2 hs.2.1 ht hcl
  rw [he,QZ t ht] at htan
  simpa only [zero_add] using htan

end CriticalCollapse.Ria279
