module

public import CriticalCollapse.Proofs.Ria279.F2OffSourceFive
public import CriticalCollapse.Proofs.Ria279.F2CentreSourceFive
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-F2, B22 (RI-GAPS-B L219–253): the second outgoing
forcing derivative has the source T2 bound everywhere, including Gamma,
with coefficient depending only on |Lambda| and C0. -/
theorem ribF2_source5 {Λ c K C uIn : ℝ}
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
    let C3R := CSa+2*CSb+CQl
    let C3B := 1+|C3R|
    let CP := 2*C+(|Λ|/2)*C
    let CQ := 2*C+4*J
    let CS := 4*J+2*C
    let CW := (|Λ|/2)*(CL+3*C/4)
    let CP2 := CS+CW
    let CQ2 := CS+C3B
    let QF := CP2+2*CP+4*C+CQ2+2*CQ
    let Q := 1+|QF|+|CF/2|
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, |partialV D (partialV D (scalarForcing D r c)) p| ≤
      Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B CP CQ CS CW CP2 CQ2 QF Q D
  have hcoeff := regionI_higherCoefficient_pair QF (CF/2)
  have hQF : QF ≤ Q := hcoeff.2.1
  have hCF : CF/2 ≤ Q := hcoeff.2.2
  have H := ribF2_offCentre_source5 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have Z := ribF2_centre_source5 hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  intro p hpD
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr (hD0 hpD).2.ne
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    rw [eq]
    have hz := Z p.1 (eq ▸ hpD)
    change |partialV D (partialV D (scalarForcing D r c)) (p.1,p.1)| ≤ (CF/2)*|p.1|^(-1:ℝ) at hz
    rw [mul_assoc,ribF2_centreWeight (d := c^2) hU]
    exact hz.trans (mul_le_mul_of_nonneg_right hCF (Real.rpow_nonneg (abs_nonneg p.1) _))
  · have hh := H p hpD (lt_of_le_of_ne hpD.2.2.1 hdg)
    change |partialV D (partialV D (scalarForcing D r c)) p| ≤ QF*(|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 at hh
    have he := ribF2_finalWeight (d := c^2) hU hV
    have hh' : |partialV D (partialV D (scalarForcing D r c)) p| ≤ QF*(|p.1|^(c^2+1)*|p.2|^(-c^2-2)) := by
      calc
        _ ≤ QF*(|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 := hh
        _ = _ := by rw [show QF*(|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 = QF*((|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2) by ring,he]
    have hm := mul_le_mul_of_nonneg_right hQF
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) (c^2+1)) (Real.rpow_nonneg (abs_nonneg p.2) (-c^2-2)))
    simpa only [mul_assoc] using hh'.trans hm

end CriticalCollapse.Ria279
