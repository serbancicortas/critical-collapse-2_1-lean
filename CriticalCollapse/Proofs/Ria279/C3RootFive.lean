module

public import CriticalCollapse.Proofs.Ria279.C3ScalarSource
public import CriticalCollapse.Proofs.Ria279.C3LapseSourceFive
public import CriticalCollapse.Proofs.Ria279.C3CombineFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3R, B21 (RI-GAPS-B L190–218): the full
third outgoing radius estimate, with all scalar and lapse cancellation
terms retained and constants uniform under H/U-star/P1. -/
theorem ribC3r_source5 {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    (hunit : |uIn| ≤ 1)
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
    let CA := 2*CN
    let CL := C*(1+L)
    let Q19 := T*(1+T)+T+T*(1+CA)+CA+(|Λ|/2)*CL
    let Q20 := 1+|Λ|/2+4*Q19
    let CQl := 4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2
    let CSa := C*(1+T)^2+T+T^2/2
    let CSb := C*(1+T)*(1+CA)+2*T*(1+CA)+2*CA
    let CQ := CSa+2*CSb+CQl
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, |partialV D (partialV D (partialV D r)) p| ≤
      CQ*|p.1|^(c^2+2)*|p.2|^(-c^2-2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb CQ D
  have S := ribC3r_scalarGroups_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have O := ribC3r_lapseGroups_source5 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  intro p hpD
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr (hD0 hpD).2.ne
  have hS := S p hpD
  have hO := O p hpD
  change |ribC3rScalarA D r φ c p| ≤ CSa*(|p.1|/|p.2|)^(c^2)*(|p.1|/|p.2|)^2 ∧
    |ribC3rScalarB D r φ c p| ≤ CSb*(|p.1|/|p.2|)^(c^2)*(|p.1|/|p.2|)^2 at hS
  change |ribC3rLapse D Ω r c p| ≤ CQl*(|p.1|/|p.2|)^(c^2)*(|p.1|/|p.2|)^2 at hO
  exact ribC3r_combine hU hV (ribC3r_groupedIdentity hs hD0 hpD) hS.1 hS.2 hO

end CriticalCollapse.Ria279
