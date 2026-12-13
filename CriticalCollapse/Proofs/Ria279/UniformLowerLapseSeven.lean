module

public import CriticalCollapse.Proofs.Ria279.UniformCrudeSeven
public import CriticalCollapse.Proofs.Ria279.UniformB15Seven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Ri211 Rij276

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L115–142):
combine two source lower-estimate exports at one uniform coefficient. -/
theorem rr63aU_lowerLapse7 (Λ C0 : ℝ) (hΛ : Λ < 0) (hC0 : 1 ≤ C0) :
  let CG := 7*C0+8*|Λ| *C0^2
  let A := 4*CG+16*C0
  let B := 4*CG+2*A
  let T := 1+32*C0+4*A+A+B+(4*C0+(3/2)*A)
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
      let _f := fun q => φ q-phi c q
      (∀ p ∈ D,
        |partialU D φ p| ≤ Q/|p.1| ∧
        |partialV D φ p| ≤ Q*|p.1*p.2|^(-(1:ℝ)/2) ∧
        |partialV D (fun q => Real.log (Ω q)) p| ≤ Q/|p.2| ∧
        |partialV D Ω p| ≤ Q*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialV D (partialV D r) p| ≤ Q*r p*(|p.1|/|p.2|)^(c^2+1)) ∧
      (∀ p ∈ D,
        (∀ a b, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        (∫ s in a..b, |partialU D (partialV D (logLapseError Ω c)) (s,p.2)|) ≤
          ∫ s in p.1..p.2, (ribB15Majorant (c^2) Λ C0 T T r) (s,p.2)) ∧
        (∫ s in p.1..p.2, (ribB15Majorant (c^2) Λ C0 T T r) (s,p.2)) ≤ Q*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
        |partialV D (logLapseError Ω c) p| ≤ Q*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
        |logLapseError Ω c p| ≤ Q*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) ∧
        |Ω p-lapse c p| ≤ Q*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2))) := by
  intro CG A B T
  obtain ⟨Q0,hQ0,H0⟩ := rr63aU_crude7 Λ C0 hΛ hC0
  obtain ⟨Q1,hQ1,H1⟩ := rr63aU_b157 Λ C0 hΛ hC0
  let Q := Q0+Q1
  refine ⟨Q,add_pos hQ0 hQ1,?_⟩
  intro C hQC c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR D f
  have hC0 : Q0 ≤ C := (le_add_of_nonneg_right hQ1.le).trans hQC
  have hC1 : Q1 ≤ C := (le_add_of_nonneg_left hQ0.le).trans hQC
  exact ⟨H0 C hC0 c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR,
    H1 C hC1 c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR⟩

end CriticalCollapse.Ria279
