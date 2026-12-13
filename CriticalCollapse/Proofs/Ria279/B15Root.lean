module

public import CriticalCollapse.Proofs.Ria279.B15Lapse

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node RIB-B15 (RI-GAPS-B L72–99,L126–161): all B15-M,
B15a, B15L and B15b clauses under H, U and P1, including Gamma and
every incoming subinterval. The explicit common coefficient depends
only on |Lambda| and C0 and is fixed before uIn and the fields. -/
theorem ribB15_source {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
    let Q := 1+L+4*L+4*L*C
    let D := regionK (c^2) K uIn
    let M := ribB15Majorant (c^2) Λ C T T r
    ∀ p ∈ D,
      (∀ a b, p.1 ≤ a → a ≤ b → b ≤ p.2 →
        (∫ s in a..b, |partialU D (partialV D (logLapseError Ω c)) (s,p.2)|) ≤
          ∫ s in p.1..p.2, M (s,p.2)) ∧
      (∫ s in p.1..p.2, M (s,p.2)) ≤ Q*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialV D (logLapseError Ω c) p| ≤ Q*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
      |logLapseError Ω c p| ≤ Q*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) ∧
      |Ω p-lapse c p| ≤ Q*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) := by
  intro CG A B T L Q D M
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hQL : L ≤ Q := by dsimp [Q]; nlinarith only [hL,mul_nonneg hL hC0]
  have hQ4 : 4*L ≤ Q := by dsimp [Q]; nlinarith only [hL,mul_nonneg hL hC0]
  have hQC : 4*L*C ≤ Q := by dsimp [Q]; nlinarith only [hL,mul_nonneg hL hC0]
  have H := ribB15_bulk_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have J := ribB15_logLapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  intro p hpD
  have hr := (hdata.1 p hpD).1
  have h := H p hpD
  have j := J p hpD
  have h1 := mul_le_mul_of_nonneg_right hQL
    (show 0 ≤ r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hQ4
    (show 0 ≤ r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) by positivity)
  have h4 := mul_le_mul_of_nonneg_right hQC
    (show 0 ≤ r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) by positivity)
  change IntervalIntegrable (fun s => M (s,p.2)) volume p.1 p.2 ∧ _ at h
  change |logLapseError Ω c p| ≤ 4*L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2+1/2)) ∧
    |logLapseError Ω c p| ≤ 4*L*epsilonK (c^2) K uIn ∧
    |Ω p-lapse c p| ≤ 4*L*C*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) at j
  refine ⟨h.2.1,?_,?_,?_,?_⟩
  · have hh := h.2.2.1
    change (∫ s in p.1..p.2, M (s,p.2)) ≤ L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) at hh
    nlinarith only [hh,h1]
  · have hh := h.2.2.2
    change |partialV D (logLapseError Ω c) p| ≤ L*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) at hh
    nlinarith only [hh,h1]
  · nlinarith only [j.1,h2]
  · nlinarith only [j.2.2,h4]

end CriticalCollapse.Ria279
