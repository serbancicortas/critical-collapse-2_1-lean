module

public import CriticalCollapse.Proofs.Ria279.C3RootFive
public import CriticalCollapse.Proofs.Ria279.HigherSourceSetup
public import CriticalCollapse.Proofs.Ria279.HigherCoefficientFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c3-r-bound
(arXiv v1 L.1247–1255): the full third radius estimate on frozen Region I,
with the common constant and cutoff before initial time and solution. -/
theorem mainPropositionRegionI_c3_rBound5 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    ∀ p ∈ D, |partialV D (partialV D (partialV D r)) p| ≤
      Q*|p.1|^(c^2+2)*|p.2|^(-c^2-2) := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  let C0 := max 3 (radiusConstant Λ (c^2))
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hC03 : 3 ≤ C0 := le_max_left _ _
  have hC0 : 1 ≤ C0 := by linarith only [hC03]
  have hC00 : 0 ≤ C0 := by linarith only [hC03]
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
  let CQ := CSa+2*CSb+CQl
  obtain ⟨U,hU,H⟩ := regionI_higherSourceInputs c Λ hΛ hc hc1
  refine ⟨1+|CQ|,by positivity,U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata
  obtain ⟨hsk,hunit,hsmall,hP1,_hΩ3,hφ3,hΓ,hpR,hqR,hrrR,hΩR⟩ := H uIn huIn Ω r φ hs hdata
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK (by linarith only [hc])
  rw [heD]
  have J := ribC3r_source5 hΛ hc hc1 hK hC0 huIn.2 hsmall hP1 hunit hsk hΓ hpR hqR hrrR hφ3 hΩR
  intro p hpD
  have hh := J p hpD
  change |partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn)
    (partialV (regionK (c^2) K uIn) r)) p| ≤ CQ*|p.1|^(c^2+2)*|p.2|^(-c^2-2) at hh
  exact regionI_higherCoefficient_enlarge
    (Real.rpow_nonneg (abs_nonneg p.1) _) (Real.rpow_nonneg (abs_nonneg p.2) _) hh

end CriticalCollapse.Ria279
