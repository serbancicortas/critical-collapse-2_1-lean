module

public import CriticalCollapse.Proofs.Ria279.C2CrudeSource
public import CriticalCollapse.Proofs.Ria279.C2CrudeRadius

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-L (C2PHI-I L67–106,L273–298): all five
crude derivative estimates E4 under exactly H, U and P1. The common
explicit constant depends only on |Lambda| and C0; all derivatives
are within D, and the conclusions include Gamma. -/
theorem c2phiL_source {Λ c K C uIn : ℝ}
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
    let Q := 1+T+(1+L)+C*(1+L)+4*J
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |partialU D φ p| ≤ Q/|p.1| ∧
      |partialV D φ p| ≤ Q*|p.1*p.2|^(-(1:ℝ)/2) ∧
      |partialV D (fun q => Real.log (Ω q)) p| ≤ Q/|p.2| ∧
      |partialV D Ω p| ≤ Q*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialV D (partialV D r) p| ≤ Q*r p*(|p.1|/|p.2|)^(c^2+1) := by
  intro CG A B T L J Q D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hTS : 1+T ≤ Q := by dsimp [Q]; nlinarith only [hL,hJ,mul_nonneg hC0 (show 0 ≤ 1+L by positivity)]
  have hLS : 1+L ≤ Q := by dsimp [Q]; nlinarith only [hT,hJ,mul_nonneg hC0 (show 0 ≤ 1+L by positivity)]
  have hOS : C*(1+L) ≤ Q := by dsimp [Q]; nlinarith only [hT,hL,hJ]
  have hRS : 4*J ≤ Q := by dsimp [Q]; nlinarith only [hT,hL,mul_nonneg hC0 (show 0 ≤ 1+L by positivity)]
  have S := c2phiL_scalar_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have O := c2phiL_lapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R := c2phiL_radius_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  intro p hpD
  have s := S p hpD
  have o := O p hpD
  have rbd := (R p hpD).2
  change |partialU D φ p| ≤ (1+T)/|p.1| ∧ |partialV D φ p| ≤ (1+T)*|p.1*p.2|^(-(1:ℝ)/2) at s
  change |partialV D (fun q => Real.log (Ω q)) p| ≤ (1+L)/|p.2| ∧
    |partialV D Ω p| ≤ C*(1+L)*|p.1|^(c^2)*|p.2|^(-c^2-1) at o
  change |partialV D (partialV D r) p| ≤ 4*J*r p*(|p.1|/|p.2|)^(c^2+1) at rbd
  have hr := (hdata.1 p hpD).1
  refine ⟨s.1.trans (div_le_div_of_nonneg_right hTS (abs_nonneg _)),
    s.2.trans (mul_le_mul_of_nonneg_right hTS (by positivity)),
    o.1.trans (div_le_div_of_nonneg_right hLS (abs_nonneg _)),?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_right hOS
      (show 0 ≤ |p.1|^(c^2)*|p.2|^(-c^2-1) by positivity)
    nlinarith only [o.2,hm]
  · have hm := mul_le_mul_of_nonneg_right hRS
      (show 0 ≤ r p*(|p.1|/|p.2|)^(c^2+1) by positivity)
    nlinarith only [rbd,hm]

end CriticalCollapse.Ria279
