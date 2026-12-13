module

public import CriticalCollapse.Proofs.Ria279.E6Off
public import CriticalCollapse.Proofs.Ria279.E6CentreSource

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-MAIN, E6 (C2PHI-I L335–369): the full weighted
third scalar estimate on Region I, including Gamma, under H/U/P1 alone. -/
theorem c2phiMain_weightedThird_source {Λ c K C uIn : ℝ}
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
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D,
      |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        CW*Real.sqrt (r p)*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CF CN CW D f
  have H := c2phiMain_weightedThird_offCentre hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have Z := c2phiMain_weightedThird_centre_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  intro p hpD
  by_cases hdg : p.1 = p.2
  · rw [Z p hpD hdg,abs_zero]
    have hC0 : 0 ≤ C := by linarith only [hC]
    have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hCF : 0 ≤ CF := by dsimp [CF]; positivity
    have hCN : 0 ≤ CN := by dsimp [CN]; positivity
    have hCW : 0 ≤ CW := by dsimp [CW]; positivity
    positivity
  · exact H p hpD (lt_of_le_of_ne hpD.2.2.1 hdg)

end CriticalCollapse.Ria279
