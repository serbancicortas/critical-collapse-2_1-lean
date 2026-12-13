module

public import CriticalCollapse.Proofs.Ria279.C2MainRoot

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Ri211 Rij276

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L115–142):
c2phiMain_source has coefficients fixed from |Lambda| and C0
before the admissible parameters, initial time and fields. -/
theorem rr63aU_c2main7 (Λ C0 : ℝ) (hΛ : Λ < 0) (hC0 : 1 ≤ C0) :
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
      let f := fun q => φ q-phi c q
      ∀ p ∈ D,
        |partialV D (scalarForcing D r c) p| ≤ Q*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        Q*Real.sqrt (r p)*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialV D (partialV D f) p| ≤ Q*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
        |partialU D (partialV D (partialV D f)) p| ≤ Q*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  let CG := 7*C0+8*|Λ| *C0^2
  let A := 4*CG+16*C0
  let B := 4*CG+2*A
  let T := 1+32*C0+4*A+A+B+(4*C0+(3/2)*A)
  let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C0
  let J := (|Λ|/2)*(C0*(1+L)+3*C0/4)
  let CF := (2*C0+(|Λ|/2)*C0)+(2*C0+4*J)+4*C0
  let CN := CF+3*T+((|Λ|/2)*C0)*T+(4*J)*T
  let CW := CN/2+4*T+2*((|Λ|/2)*C0)*T+12*J*T
  let QC := 1+CF+CW+5*CN
  let Q := 1+|QC|
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hQ0 : QC ≤ Q := by dsimp only [Q]; linarith only [le_abs_self (QC),abs_nonneg (QC)]
  refine ⟨Q,hQ,?_⟩
  intro C hQC
  have hQ0C : QC ≤ C := hQ0.trans hQC
  intro c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR D f p hpD
  have H := c2phiMain_source hΛ hc hc1 hK hC0 huIn hsmall hP1 hs hΓ hpR hqR hrrR hφ3 hΩR p hpD
  have hr : 0 ≤ r p := by
    have H0 := c2phiE_source hΛ hc hc1 hK huIn hC0 hsmall hP1 hs hΓ hpR hqR hrrR hφ3 hΩR p hpD
    have hh := H0.1.2.2.2.2.1
    linarith only [hh,hpD.2.2.1]
  refine ⟨?_,?_,?_,?_⟩
  · exact (H.1).trans (by gcongr)
  · exact (H.2.1).trans (by gcongr)
  · exact (H.2.2.1).trans (by gcongr)
  · exact (H.2.2.2).trans (by gcongr)

end CriticalCollapse.Ria279
