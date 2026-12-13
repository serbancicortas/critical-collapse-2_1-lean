module

public import CriticalCollapse.Proofs.Ria279.C3LapseTransportSix
public import CriticalCollapse.Proofs.Ria279.C3LapseDifferenceSix
public import CriticalCollapse.Proofs.Ria279.C3LapseB24RootSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3LAPSE (RI-GAPS-B L326–351): B24 and B25,
including the exact incoming integral, vanishing third centre jet and
literal background-subtracted third derivative. All regularity upgrades
are derived from source H/U/P1. One coefficient is fixed before c,K,time. -/
theorem ribC3lapse_source6 (Λ C : ℝ) (hΛ : Λ < 0) (hC : 1 ≤ C) :
    ∃ Q > 0, ∀ (c K uIn : ℝ)
    (_hc : 3/4 ≤ c^2) (_hc1 : c^2 < 1) (_hK : 0 < K) (_huIn : uIn < 0)
    (_hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (_hP1 : K*|uIn|^(c^2+1) < 1)
    (_hunit : |uIn| ≤ 1)
    (Ω r φ : ℝ × ℝ → ℝ) (_hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (_hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (_hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (_hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (_hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (_hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (_hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    , let D := regionK (c^2) K uIn
      (∀ p ∈ D, |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
        Q*|p.1|^(c^2)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, partialV D (partialV D (partialV D (logLapseError Ω c))) p =
        -∫ s in p.1..p.2, partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) (s,p.2) ∧
        |partialV D (partialV D (partialV D (logLapseError Ω c))) p| ≤
          Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ t, (t,t) ∈ D → partialV D (partialV D (partialV D (logLapseError Ω c))) (t,t) = 0) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
        partialV D (partialV D (partialV D (fun q => Real.log (lapse c q)))) p| ≤
          Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ t, (t,t) ∈ D →
        partialU D (partialV D (logLapseError Ω c)) (t,t) = Λ/2 ∧
        partialV D (partialU D (partialV D (logLapseError Ω c))) (t,t) = 0) := by
  obtain ⟨Q,hQ,H24⟩ := ribC3lapse_B24_source6 Λ C hΛ hC
  refine ⟨Q,hQ,?_⟩
  intro c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hp hq hrr hφ3 hΩ D
  have H := H24 c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hp hq hrr hφ3 hΩ
  have hL2 := ribC3lapse_firstJet_C2_source6 hK hC huIn hP1 hs hΓ hrr hφ3
  have hZ := ribC3lapse_centre_third_source6 hK hC huIn hP1 hs hΓ hrr hφ3
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  have HB := ribC3lapse_B25_firstJet6 hs hD0 hφ3 hL2 hcl
    (fun _ h => riaEs_region_triangle (sq_nonneg c) hK h) hQ.le hZ H
  refine ⟨H,HB,hZ,?_,?_⟩
  · intro p hpD
    rw [← ribC3lapse_third_difference_source6 hs hD0 hL2 p hpD]
    exact (HB p hpD).2
  · intro t ht
    refine ⟨?_,ribC3lapse_waveCentre_first hK hC huIn hP1 hs hΓ hrr hφ3 t ht⟩
    have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
    have hj := (regionI_scalarJets_of_p1 hK huIn hP1 hs hdata).1 t ht
    have he := rr63aC1_lapseWave (c := c) hs hD0 ht
    rw [hj.1,hj.2.1,(hΓ t ht).2.2.1] at he
    simpa only [zero_mul,mul_zero,add_zero,neg_zero,zero_add,mul_one] using he

end CriticalCollapse.Ria279
