module

public import CriticalCollapse.Proofs.Ria279.C3PhiScalarSourceFive
public import CriticalCollapse.Proofs.Ria279.F2ParentFive
public import CriticalCollapse.Proofs.Ria279.HigherSmoothFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c3-phi-estimates, second
clause (arXiv v1 L.1263): the actual third scalar difference bound on frozen
Region I, with constants/cutoff before initial time and fields. Qualitative
C4 regularity is derived from landed smoothness. -/
theorem mainPropositionRegionI_c3_phiThird5 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    ∀ p ∈ D, |partialV D (partialV D (partialV D (fun q => φ q-garfinklePhi c q))) p| ≤
      Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  obtain ⟨Fbound,hFbound,UF,hUF,HF⟩ := mainPropositionRegionI_forcingSecond5 c Λ hΛ hc hc1
  obtain ⟨UI,hUI,HI⟩ := regionI_higherSourceInputs c Λ hΛ hc hc1
  obtain ⟨US,hUS,HS⟩ := regionI_higherSmoothness5 c Λ hΛ hc hc1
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
  let CB := 3*CN
  let CU := (|Λ|/2)*C0
  let N := Fbound+5*CB+4*(4*J)*T+2*CU*CA+J*T+C3B*T
  let NC := 1+|N|
  let U := min UF (min UI US)
  have hU : 0 < U := lt_min hUF (lt_min hUI hUS)
  refine ⟨8*NC,mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg N)),U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata
  have hIF : uIn ∈ Ico (-UF) 0 := ⟨by have hh := min_le_left UF (min UI US); linarith only [huIn.1,hh],huIn.2⟩
  have hII : uIn ∈ Ico (-UI) 0 := ⟨by have hh := (min_le_right UF (min UI US)).trans (min_le_left UI US); linarith only [huIn.1,hh],huIn.2⟩
  have hIS : uIn ∈ Ico (-US) 0 := ⟨by have hh := (min_le_right UF (min UI US)).trans (min_le_right UI US); linarith only [huIn.1,hh],huIn.2⟩
  have hF2 := HF uIn hIF Ω r φ hs hdata
  have hφ4 : ContDiffOn ℝ 4 φ D := (HS uIn hIS Ω r φ hs hdata).2.2.of_le (by norm_num)
  obtain ⟨hsk,hunit,hsmall,hP1,_hΩ3,hφ3,hΓ,hpR,hqR,hrrR,hΩR⟩ := HI uIn hII Ω r φ hs hdata
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK (by linarith only [hc])
  change ∀ p ∈ D, |partialV D (partialV D (scalarForcing D r c)) p| ≤
    Fbound*|p.1|^(c^2+1)*|p.2|^(-c^2-2) at hF2
  rw [heD] at hF2 hφ4 ⊢
  let G := regionK (c^2) K uIn
  have H := ribC3phi_scalarThird_smooth_of_inputs5 hΛ hc hc1 hK hC0 huIn.2 hsmall hP1 hunit
    hsk hΓ hpR hqR hrrR hφ3 hΩR hφ4 hFbound.le hF2
  have hD0 : G ⊆ D0 := regionK_subset_D0 hK
  have he : EqOn (fun q => φ q-garfinklePhi c q) (fun q => φ q-phi c q) G := by
    intro p hp
    dsimp only
    rw [GarfProv.phi_eq c (hD0 hp)]
  have heV : EqOn (partialV G (fun q => φ q-garfinklePhi c q))
      (partialV G (fun q => φ q-phi c q)) G := fun p hp => partialV_congr he hp
  have heVV : EqOn (partialV G (partialV G (fun q => φ q-garfinklePhi c q)))
      (partialV G (partialV G (fun q => φ q-phi c q))) G := fun p hp => partialV_congr heV hp
  intro p hp
  rw [partialV_congr heVV hp]
  exact H p hp

end CriticalCollapse.Ria279
