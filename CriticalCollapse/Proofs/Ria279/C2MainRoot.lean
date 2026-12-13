module

public import CriticalCollapse.Proofs.Ria279.C2Combine

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN (C2PHI-I L67–106,L299–426): all four
source clauses E5, E6, C2a and C2b, on the full Region I including Gamma,
with one coefficient depending only on |Lambda| and C0. -/
theorem c2phiMain_source {Λ c K C uIn : ℝ}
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
    let J := (|Λ|/2)*(C*(1+L)+3*C/4)
    let CF := (2*C+(|Λ|/2)*C)+(2*C+4*J)+4*C
    let CN := CF+3*T+((|Λ|/2)*C)*T+(4*J)*T
    let CW := CN/2+4*T+2*((|Λ|/2)*C)*T+12*J*T
    let Q := 1+CF+CW+5*CN
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D,
      |partialV D (scalarForcing D r c) p| ≤ Q*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        Q*Real.sqrt (r p)*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialV D (partialV D f) p| ≤ Q*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialU D (partialV D (partialV D f)) p| ≤ Q*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CF CN CW Q D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCW : 0 ≤ CW := by dsimp [CW]; positivity
  have hQF : CF ≤ Q := by dsimp [Q]; linarith only [hCN,hCW]
  have hQW : CW ≤ Q := by dsimp [Q]; linarith only [hCN,hCF]
  have hQA : 2*CN ≤ Q := by dsimp [Q]; linarith only [hCN,hCW,hCF]
  have hQB : 3*CN ≤ Q := by dsimp [Q]; linarith only [hCN,hCW,hCF]
  have E5 := c2phiMain_forcingV_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have E6 := c2phiMain_weightedThird_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have C2 := c2phiMain_scalarSecond_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  exact c2phiMain_combine hQF hQW hQA hQB (fun p hpD => (hdata.1 p hpD).1)
    E5 E6 (fun p hpD => (C2 p hpD).1) (fun p hpD => (C2 p hpD).2)

end CriticalCollapse.Ria279
