module

public import CriticalCollapse.Proofs.Ria279.C3PhiRootSix
public import CriticalCollapse.Proofs.Ria279.C3LapseRootSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Ri211 Rij276

/-- Graph node RR-63A-U, uniform B23–B25 package
(RR-63A-CLOSE L48–57,L115–142): the scalar and lapse third-order
source estimates and their literal integral majorants share one coefficient
fixed from |Lambda| and C0 before every admissible parameter and field. -/
theorem rr63aU_third7 (Λ C0 : ℝ) (hΛ : Λ < 0) (hC0 : 1 ≤ C0) :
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
      let G := partialV D (partialV D (partialU D (partialV D (fun q => Real.sqrt (r q)*f q))))
      (∀ p ∈ D, p.1 < p.2 → |G p| ≤ Q*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, |partialV D (partialV D (partialV D f)) p| ≤ Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
      (∀ p ∈ D, ∀ a b : ℝ, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        IntervalIntegrable (fun s => G (s,p.2)) volume p.1 p.2 ∧
        (∫ s in a..b, |G (s,p.2)|) ≤ 8*Q*Real.sqrt (r p)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) ∧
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
  obtain ⟨QP,hQP,HP⟩ := ribC3phi_source6 Λ C0 hΛ hC0
  obtain ⟨QL,hQL,HL⟩ := ribC3lapse_source6 Λ C0 hΛ hC0
  let Q := QP+QL
  have hQ : 0 < Q := add_pos hQP hQL
  have hPQ : QP ≤ Q := le_add_of_nonneg_right hQL.le
  have hLQ : QL ≤ Q := le_add_of_nonneg_left hQP.le
  refine ⟨Q,hQ,?_⟩
  intro C hQC
  have hPQC : QP ≤ C := hPQ.trans hQC
  have hLQC : QL ≤ C := hLQ.trans hQC
  intro c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR D f G
  have P := HP c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR
  have L := HL c K uIn hc hc1 hK huIn hsmall hP1 hunit Ω r φ hs hΓ hpR hqR hrrR hφ3 hΩR
  have hr (p : ℝ × ℝ) (hp : p ∈ D) : 0 ≤ r p := by
    have E := c2phiE_source hΛ hc hc1 hK huIn hC0 hsmall hP1 hs hΓ hpR hqR hrrR hφ3 hΩR p hp
    linarith only [E.1.2.2.2.2.1,hp.2.2.1]
  refine ⟨?_,?_,?_,?_,?_,L.2.2.1,?_,L.2.2.2.2⟩
  · intro p hp hlt
    have hr0 := hr p hp
    exact (P.1 p hp hlt).trans (by gcongr)
  · intro p hp
    exact (P.2.1 p hp).trans (by gcongr)
  · intro p hp a b ha hab hb
    have hr0 := hr p hp
    obtain ⟨hI,hB⟩ := P.2.2 p hp a b ha hab hb
    exact ⟨hI,hB.trans (by gcongr)⟩
  · intro p hp
    exact (L.1 p hp).trans (by gcongr)
  · intro p hp
    have hh := L.2.1 p hp
    exact ⟨hh.1,hh.2.trans (by gcongr)⟩
  · intro p hp
    exact (L.2.2.2.1 p hp).trans (by gcongr)

end CriticalCollapse.Ria279
