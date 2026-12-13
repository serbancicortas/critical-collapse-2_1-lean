module

public import CriticalCollapse.Proofs.Ria279.LapseRoot

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Ri211 Rij276

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L115–142):
ribLapse2_source has one coefficient fixed from |Lambda| and C0
before the admissible parameters, initial time and fields. -/
theorem rr63aU_lapse7 (Λ C0 : ℝ) (hΛ : Λ < 0) (hC0 : 1 ≤ C0) :
    ∃ Q > 0, ∀ (c K uIn : ℝ)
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
        |partialV D (partialV D Ω) p| ≤ Q*|p.1|^(c^2)*|p.2|^(-c^2-2) := by
  let CG := 7*C0+8*|Λ| *C0^2
  let A := 4*CG+16*C0
  let B := 4*CG+2*A
  let T := 1+32*C0+4*A+A+B+(4*C0+(3/2)*A)
  let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C0
  let J := (|Λ|/2)*(C0*(1+L)+3*C0/4)
  let CF := (2*C0+(|Λ|/2)*C0)+(2*C0+4*J)+4*C0
  let CN := CF+3*T+((|Λ|/2)*C0)*T+(4*J)*T
  let CA := 2*CN
  let CL := C0*(1+L)
  let Q19 := T*(1+T)+T+T*(1+CA)+CA+(|Λ|/2)*CL
  let Q20 := 1+|Λ|/2+4*Q19
  let QΩ := C0*(Q20+(1+L)^2)
  let Qr := 1+5*Q19+Q20+QΩ
  let Q := 1+|Qr|
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hCQ : Qr ≤ Q := by dsimp only [Q]; linarith only [le_abs_self Qr]
  refine ⟨Q,hQ,?_⟩
  intro c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR D p hpD
  have H := ribLapse2_source hΛ hc hc1 hK hC0 huIn hsmall hP1 hunit hs hΓ hpR hqR hrrR hφ3 hΩR p hpD
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (H.1).trans (by gcongr)
  · exact H.2.1
  · exact (H.2.2.1).trans (by gcongr)
  · exact (H.2.2.2.1).trans (by gcongr)
  · exact (H.2.2.2.2).trans (by gcongr)

end CriticalCollapse.Ria279
