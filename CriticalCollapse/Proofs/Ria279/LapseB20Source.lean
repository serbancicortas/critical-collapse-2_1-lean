module

public import CriticalCollapse.Proofs.Ria279.LapseTransportInputs
public import CriticalCollapse.Proofs.Ria279.LapseForcingRegularity
public import CriticalCollapse.Proofs.Ria279.LapseB19Source
public import CriticalCollapse.Proofs.Ria279.LapseSecondCentre

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2, B20a (RI-GAPS-B L173–180):
the actual second outgoing log-lapse error satisfies the radius-weighted
and displayed source bounds, with no third lapse regularity premise. -/
theorem ribLapse2_B20a_source {Λ c K C uIn : ℝ}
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
    let CA := 2*CN
    let CL := C*(1+L)
    let Q19 := T*(1+T)+T+T*(1+CA)+CA+(|Λ|/2)*CL
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤
        4*Q19*r p*(|p.1|^(c^2)*|p.2|^(-c^2-1)) ∧
      |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤
        4*Q19*(|p.1|/|p.2|)^(c^2+1) := by
  intro CG A B T L J CF CN CA CL Q19 D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := by dsimp [CA]; positivity
  have hCL : 0 ≤ CL := by dsimp [CL]; positivity
  have hQ : 0 ≤ Q19 := by dsimp [Q19]; positivity
  have H := ribLapse2_B19_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have Z := ribLapse2_centre_source hK hC huIn hP1 hs hΓ hrr
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  exact ribLapse2_B20a_of_inputs hs hD0 hφ3 (sq_nonneg c) hQ H Z
    (fun p hpD => by linarith only [(E p hpD).1.2.2.2.2.1,hpD.2.2.1])
    (fun p hpD => by linarith only [(E p hpD).1.2.2.2.2.1])
    (fun p hpD => by
      rw [abs_of_neg hpD.2.1]
      linarith only [(E p hpD).1.2.2.2.2.2.1,(hD0 hpD).2,hpD.2.1])
    (fun p hpD => riaEs_region_triangle (sq_nonneg c) hK hpD)

end CriticalCollapse.Ria279
