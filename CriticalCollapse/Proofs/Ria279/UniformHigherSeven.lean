module

public import CriticalCollapse.Proofs.Ria279.UniformLapseSeven
public import CriticalCollapse.Proofs.Ria279.UniformB20Seven
public import CriticalCollapse.Proofs.Ria279.UniformRadiusSeven
public import CriticalCollapse.Proofs.Ria279.UniformF2Seven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Ri211 Rij276

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L115–142):
the B19–B22 estimates share one coefficient fixed before c,K,uIn and fields. -/
theorem rr63aU_higher7 (Λ C0 : ℝ) (hΛ : Λ < 0) (hC0 : 1 ≤ C0) :
    ∃ P > 0, ∀ Q : ℝ, P ≤ Q → ∀ (c K uIn : ℝ)
    (_hc : 3/4 ≤ c^2) (_hc1 : c^2 < 1) (_hK : 0 < K) (_huIn : uIn < 0)
    (_hsmall : C0*epsilonK (c^2) K uIn ≤ 1/64)
    (_hP1 : K*|uIn|^(c^2+1) < 1)
    (_hunit : |uIn| ≤ 1)
    (Ω r φ : ℝ × ℝ → ℝ) (_hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (_hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (_hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C0*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (_hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C0*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (_hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C0*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (_hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (_hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C0*(|p.1|/|p.2|)^(c^2))

    , let D := regionK (c^2) K uIn
      ∀ p ∈ D,
        |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤ Q*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        (p.1 = p.2 → partialV D (partialV D (fun q => Real.log (Ω q))) p =
        |Λ|/2+partialV D (partialV D (fun q => Real.log (lapse c q))) p) ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p-
        partialV D (partialV D (fun q => Real.log (lapse c q))) p+Λ/2| ≤ Q*(|p.1|/|p.2|)^(c^2+1) ∧
        |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ Q/|p.2|^2 ∧
        |partialV D (partialV D Ω) p| ≤ Q*|p.1|^(c^2)*|p.2|^(-c^2-2) ∧
        |partialV D (partialV D Ω) p-partialV D (partialV D (lapse c)) p| ≤
      Q*(|p.1|/|p.2|)^(2*c^2+3/2) ∧
        |partialV D (partialV D (partialV D r)) p| ≤
      Q*|p.1|^(c^2+2)*|p.2|^(-c^2-2) ∧
        |partialV D (partialV D (scalarForcing D r c)) p| ≤
      Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  obtain ⟨Q0,hQ0,H0⟩ := rr63aU_lapse7 Λ C0 hΛ hC0
  obtain ⟨Q1,hQ1,H1⟩ := rr63aU_b20b7 Λ C0 hΛ hC0
  obtain ⟨Q2,hQ2,H2⟩ := rr63aU_radius7 Λ C0 hΛ hC0
  obtain ⟨Q3,hQ3,H3⟩ := rr63aU_f27 Λ C0 hΛ hC0
  let Q := Q0+Q1+Q2+Q3
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hCQ0 : Q0 ≤ Q := by dsimp only [Q]; linarith only [hQ0,hQ1,hQ2,hQ3]
  have hCQ1 : Q1 ≤ Q := by dsimp only [Q]; linarith only [hQ0,hQ1,hQ2,hQ3]
  have hCQ2 : Q2 ≤ Q := by dsimp only [Q]; linarith only [hQ0,hQ1,hQ2,hQ3]
  have hCQ3 : Q3 ≤ Q := by dsimp only [Q]; linarith only [hQ0,hQ1,hQ2,hQ3]
  refine ⟨Q,hQ,?_⟩
  intro C hQC
  have hNewQ0 : Q0 ≤ C := hCQ0.trans hQC
  have hNewQ1 : Q1 ≤ C := hCQ1.trans hQC
  have hNewQ2 : Q2 ≤ C := hCQ2.trans hQC
  have hNewQ3 : Q3 ≤ C := hCQ3.trans hQC
  intro c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR D p hpD
  have h0 := H0 c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR p hpD
  have h1 := H1 c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR p hpD
  have h2 := H2 c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR p hpD
  have h3 := H3 c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR p hpD
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (h0.1).trans (by gcongr)
  · exact h0.2.1
  · exact (h0.2.2.1).trans (by gcongr)
  · exact (h0.2.2.2.1).trans (by gcongr)
  · exact (h0.2.2.2.2).trans (by gcongr)
  · exact (h1).trans (by gcongr)
  · exact (h2).trans (by gcongr)
  · exact (h3).trans (by gcongr)

end CriticalCollapse.Ria279
