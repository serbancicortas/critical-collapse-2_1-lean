module

public import CriticalCollapse.Proofs.Ria279.F2RootFive
public import CriticalCollapse.Proofs.Ria279.HigherSourceSetup

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-F2, frozen Region I export (arXiv v1 L.1261): the
forcing second derivative estimate, with coefficient and cutoff fixed
before initial time and fields. -/
theorem mainPropositionRegionI_forcingSecond5 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    ∀ p ∈ D, |partialV D (partialV D (scalarForcing D r c)) p| ≤
      Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  let C0 := max 3 (radiusConstant Λ (c^2))
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hC03 : 3 ≤ C0 := le_max_left _ _
  have hC0 : 1 ≤ C0 := by linarith only [hC03]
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
  let CQl := 4*J*(1+L)+C0*Q20+(|Λ|/2+4*Q19)/2
  let CSa := C0*(1+T)^2+T+T^2/2
  let CSb := C0*(1+T)*(1+CA)+2*T*(1+CA)+2*CA
  let C3R := CSa+2*CSb+CQl
  let C3B := 1+|C3R|
  let CP := 2*C0+(|Λ|/2)*C0
  let CQ := 2*C0+4*J
  let CS := 4*J+2*C0
  let CW := (|Λ|/2)*(CL+3*C0/4)
  let CP2 := CS+CW
  let CQ2 := CS+C3B
  let QF := CP2+2*CP+4*C0+CQ2+2*CQ
  let Q := 1+|QF|+|CF/2|
  have hQ : 0 < Q := (regionI_higherCoefficient_pair QF (CF/2)).1
  obtain ⟨U,hU,H⟩ := regionI_higherSourceInputs c Λ hΛ hc hc1
  refine ⟨Q,hQ,U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata
  obtain ⟨hsk,hunit,hsmall,hP1,_hΩ3,hφ3,hΓ,hpR,hqR,hrrR,hΩR⟩ := H uIn huIn Ω r φ hs hdata
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK (by linarith only [hc])
  rw [heD]
  exact ribF2_source5 hΛ hc hc1 hK hC0 huIn.2 hsmall hP1 hunit hsk hΓ hpR hqR hrrR hφ3 hΩR

end CriticalCollapse.Ria279
