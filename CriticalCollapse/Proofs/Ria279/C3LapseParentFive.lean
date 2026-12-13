module

public import CriticalCollapse.Proofs.Ria279.C3LapseB24SourceFive
public import CriticalCollapse.Proofs.Ria279.C3LapseCentreFive
public import CriticalCollapse.Proofs.Ria279.C3LapseTransportFive
public import CriticalCollapse.Proofs.Ria279.C3LapseFourthFive
public import CriticalCollapse.Proofs.Ria279.C3PhiScalarParentFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c3-lapse-estimates
(arXiv v1 L.1266–1271): both quantitative third lapse estimates and the
third centre equality on frozen Region I. Constants and a common
cutoff precede initial time and fields; all higher qualitative regularity
is derived from landed smoothness. -/
theorem mainPropositionRegionI_c3_lapseEstimates5 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let L := fun q => Real.log (Ω q)
    let LG := fun q => Real.log (garfinkleOmega2 c q)
    ∀ p ∈ D,
      |partialU D (partialV D (partialV D (partialV D L))) p-
        partialU D (partialV D (partialV D (partialV D LG))) p| ≤
          Q*|p.1|^(c^2)*|p.2|^(-c^2-2) ∧
      (p.1 = p.2 → partialV D (partialV D (partialV D L)) p =
        partialV D (partialV D (partialV D LG)) p) ∧
      |partialV D (partialV D (partialV D L)) p-partialV D (partialV D (partialV D LG)) p| ≤
        Q*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  obtain ⟨Cphi,hCphi,UP,hUP,HP⟩ := mainPropositionRegionI_c3_phiThird5 c Λ hΛ hc hc1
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
  let QΩ := C0*(Q20+(1+L)^2)
  let CB := 3*CN
  let C24 := CB*(1+T)+T+2*T*(1+CA)+2*CA+T*(1+Cphi)+Cphi+(|Λ|/2)*QΩ
  let Q := 1+|C24|
  have hQ : 0 < Q := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg C24)
  have hC24Q : C24 ≤ Q := (le_abs_self C24).trans (le_add_of_nonneg_left zero_le_one)
  let U := min UP (min UI US)
  have hU : 0 < U := lt_min hUP (lt_min hUI hUS)
  refine ⟨Q,hQ,U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata Lf LGf
  have hIP : uIn ∈ Ico (-UP) 0 := ⟨by have hh := min_le_left UP (min UI US); linarith only [huIn.1,hh],huIn.2⟩
  have hII : uIn ∈ Ico (-UI) 0 := ⟨by have hh := (min_le_right UP (min UI US)).trans (min_le_left UI US); linarith only [huIn.1,hh],huIn.2⟩
  have hIS : uIn ∈ Ico (-US) 0 := ⟨by have hh := (min_le_right UP (min UI US)).trans (min_le_right UI US); linarith only [huIn.1,hh],huIn.2⟩
  have hThird := HP uIn hIP Ω r φ hs hdata
  change ∀ p ∈ D, |partialV D (partialV D (partialV D (fun q => φ q-garfinklePhi c q))) p| ≤
    Cphi*|p.1|^(c^2+1)*|p.2|^(-c^2-2) at hThird
  have hΩ4 : ContDiffOn ℝ 4 Ω D := (HS uIn hIS Ω r φ hs hdata).1.of_le (by norm_num)
  obtain ⟨hsk,hunit,hsmall,hP1,hΩ3,hφ3,hΓ,hpR,hqR,hrrR,hΩR⟩ := HI uIn hII Ω r φ hs hdata
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK (by linarith only [hc])
  rw [heD] at hThird hΩ4 ⊢
  let G := regionK (c^2) K uIn
  have hD0 : G ⊆ D0 := regionK_subset_D0 hK
  have hePhi : EqOn (fun q => φ q-garfinklePhi c q) (fun q => φ q-phi c q) G := by
    intro p hp
    dsimp only
    rw [GarfProv.phi_eq c (hD0 hp)]
  have hePhiV : EqOn (partialV G (fun q => φ q-garfinklePhi c q)) (partialV G (fun q => φ q-phi c q)) G :=
    fun p hp => partialV_congr hePhi hp
  have hePhiVV : EqOn (partialV G (partialV G (fun q => φ q-garfinklePhi c q)))
      (partialV G (partialV G (fun q => φ q-phi c q))) G := fun p hp => partialV_congr hePhiV hp
  have hThird' (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G (partialV G (partialV G (fun q => φ q-phi c q))) p| ≤
        Cphi*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
    rw [← partialV_congr hePhiVV hp]
    exact hThird p hp
  have H24 := ribC3lapse_B24_source_of_inputs5 hΛ hc hc1 hK hC0 huIn.2 hsmall hP1 hunit hsk
    hΓ hpR hqR hrrR hφ3 hΩR hCphi.le hThird'
  have hlog4 : ContDiffOn ℝ 4 Lf G := hΩ4.log (fun q hq => (hsk.2.2.2.2.2.1 q hq).ne')
  have hG0 := garfExact_solution c 4 (by norm_num)
  have hlogG4 : ContDiffOn ℝ 4 (fun q => Real.log (lapse c q)) G :=
    (hG0.2.2.1.log (fun q hq => (hG0.2.2.2.2.2.1 q hq).ne')).mono hD0
  have hlogE4 : ContDiffOn ℝ 4 (logLapseError Ω c) G := hlog4.sub hlogG4
  have hcl (q : ℝ × ℝ) (hq : q ∈ G) : q ∈ closure (interior G) := by
    obtain ⟨a,b,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn.2 hP1 q hq
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hpT)
  have h24 (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G (partialV G (partialU G (partialV G (logLapseError Ω c)))) p| ≤
        Q*|p.1|^(c^2)*|p.2|^(-c^2-2) := by
    have hh := H24 p hp
    change |partialV G (partialV G (partialU G (partialV G (logLapseError Ω c)))) p| ≤ C24*(|p.1|/|p.2|)^(c^2)/|p.2|^2 at hh
    have hU0 : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have hV0 : 0 < |p.2| := abs_pos.mpr (hD0 hp).2.ne
    have hew := ribC3lapse_weight (d := c^2) hU0 hV0
    have hh' : |partialV G (partialV G (partialU G (partialV G (logLapseError Ω c)))) p| ≤
        C24*|p.1|^(c^2)*|p.2|^(-c^2-2) := by
      calc
        _ ≤ C24*(|p.1|/|p.2|)^(c^2)/|p.2|^2 := hh
        _ = _ := by rw [show C24*(|p.1|/|p.2|)^(c^2)/|p.2|^2 = C24*((|p.1|/|p.2|)^(c^2)/|p.2|^2) by ring,hew]; ring
    exact regionI_higherCoefficient_transfer hC24Q
      (Real.rpow_nonneg (abs_nonneg p.1) _) (Real.rpow_nonneg (abs_nonneg p.2) _) hh'
  have Z := ribC3lapse_centre_third hK hC0 huIn.2 hP1 hsk hΓ hrrR hφ3 hΩ3
  have B25 := ribC3lapse_B25_of_inputs hsk hD0 hφ3 hΩ3 hcl
    (fun p hp => riaEs_region_triangle (sq_nonneg c) hK hp) hQ.le Z h24
  have heLG : EqOn LGf (fun q => Real.log (lapse c q)) G := by
    intro p hp
    dsimp only [LGf]
    rw [GarfProv.lapse_eq c (hD0 hp)]
  have heLGV : EqOn (partialV G LGf) (partialV G (fun q => Real.log (lapse c q))) G := fun p hp => partialV_congr heLG hp
  have heLGVV : EqOn (partialV G (partialV G LGf)) (partialV G (partialV G (fun q => Real.log (lapse c q)))) G := fun p hp => partialV_congr heLGV hp
  have heLGVVV : EqOn (partialV G (partialV G (partialV G LGf)))
      (partialV G (partialV G (partialV G (fun q => Real.log (lapse c q))))) G := fun p hp => partialV_congr heLGVV hp
  intro p hp
  rw [partialU_congr heLGVVV hp,heLGVVV hp]
  have e3 := ribC3lapse_third_sub hsk.2.1 (hlog4.of_le (by norm_num)) (hlogG4.of_le (by norm_num)) hp
  change partialV G (partialV G (partialV G (logLapseError Ω c))) p = _ at e3
  refine ⟨?_,?_,?_⟩
  · rw [← ribC3lapse_fourth_sub hsk.2.1 hlog4 hlogG4 hp]
    change |partialU G (partialV G (partialV G (partialV G (logLapseError Ω c)))) p| ≤ _
    rw [ribC3lapse_fourth_commute hsk.2.1 hlogE4 hcl hp]
    exact h24 p hp
  · intro hdg
    have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    have hz := Z p.1 (eq ▸ hp)
    rw [← eq,e3] at hz
    linarith only [hz]
  · rw [← e3]
    exact (B25 p hp).2

end CriticalCollapse.Ria279
