module

public import CriticalCollapse.Proofs.Ria279.LapseRoot
public import CriticalCollapse.Proofs.Ria279.B20bSourceFive
public import CriticalCollapse.Proofs.Ria279.LapseCentreFive
public import CriticalCollapse.Proofs.Ria279.HigherSourceSetup
public import CriticalCollapse.Proofs.Ria279.HigherCoefficientFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c2-lapse-estimates
(arXiv v1 L.1234–1245): both second outgoing lapse differences, the third
mixed logarithmic difference in source order, and both centre identities,
with constants before the initial time and fields on frozen Region I. -/
theorem mainPropositionRegionI_c2_lapseEstimates5 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let L := fun q => Real.log (Ω q)
    let LG := fun q => Real.log (garfinkleOmega2 c q)
    ∀ p ∈ D,
      |partialU D (partialV D (partialV D L)) p-partialU D (partialV D (partialV D LG)) p| ≤
        Q*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      (p.1 = p.2 →
        partialV D (partialV D L) p = |Λ|/2+partialU D φ p*partialV D φ p ∧
        partialV D (partialV D L) p = |Λ|/2+partialV D (partialV D LG) p) ∧
      |partialV D (partialV D L) p-partialV D (partialV D LG) p+Λ/2| ≤
        Q*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialV D (partialV D Ω) p-partialV D (partialV D (garfinkleOmega2 c)) p| ≤
        Q*(|p.1|/|p.2|)^(2*c^2+3/2) := by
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
  let QΩ := C0*(Q20+(1+L)^2)
  let Qr := 1+5*Q19+Q20+QΩ
  let CB := L+4*L*C0
  let QB := CB*(Q20+(1+L)^2)+(|Λ|/2+4*Q19)+CB*((1+L)+1)
  let Q := 1+|Qr|+|QB|
  have hcoeff := regionI_higherCoefficient_pair Qr QB
  have hQ : 0 < Q := hcoeff.1
  have hQrQ : Qr ≤ Q := hcoeff.2.1
  have hQBQ : QB ≤ Q := hcoeff.2.2
  obtain ⟨U,hU,H⟩ := regionI_higherSourceInputs c Λ hΛ hc hc1
  refine ⟨Q,hQ,U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata Lf LGf
  obtain ⟨hsk,hunit,hsmall,hP1,hΩ3,hφ3,hΓ,hpR,hqR,hrrR,hΩR⟩ := H uIn huIn Ω r φ hs hdata
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK (by linarith only [hc])
  rw [heD]
  let G := regionK (c^2) K uIn
  have hD0 : G ⊆ D0 := regionK_subset_D0 hK
  have R := ribLapse2_source hΛ hc hc1 hK hC0 huIn.2 hsmall hP1 hunit hsk hΓ hpR hqR hrrR hφ3 hΩR
  have B20b := ribLapse2B_source5 hΛ hc hc1 hK hC0 huIn.2 hsmall hP1 hunit hsk hΓ hpR hqR hrrR hφ3 hΩR
  have Z := ribLapse2_centre_full5 hΛ hK huIn.2 hP1 hsk
    (fun t ht => ⟨(hΓ t ht).2.2.1,(hΓ t ht).2.2.2.1⟩)
  have hlog3 : ContDiffOn ℝ 3 Lf G := hΩ3.log (fun q hq => (hsk.2.2.2.2.2.1 q hq).ne')
  have hG0 := garfExact_solution c 3 (by norm_num)
  have hlogG3 : ContDiffOn ℝ 3 (fun q => Real.log (lapse c q)) G :=
    (hG0.2.2.1.log (fun q hq => (hG0.2.2.2.2.2.1 q hq).ne')).mono hD0
  have heG : EqOn LGf (fun q => Real.log (lapse c q)) G := by
    intro p hp
    dsimp only [LGf]
    rw [GarfProv.lapse_eq c (hD0 hp)]
  have heGV : EqOn (partialV G LGf) (partialV G (fun q => Real.log (lapse c q))) G :=
    fun p hp => partialV_congr heG hp
  have heGVV : EqOn (partialV G (partialV G LGf))
      (partialV G (partialV G (fun q => Real.log (lapse c q)))) G := fun p hp => partialV_congr heGV hp
  have heO : EqOn (garfinkleOmega2 c) (lapse c) G := fun p hp => GarfProv.lapse_eq c (hD0 hp)
  have heOV : EqOn (partialV G (garfinkleOmega2 c)) (partialV G (lapse c)) G := fun p hp => partialV_congr heO hp
  intro p hp
  have hcl : p ∈ closure (interior G) := by
    obtain ⟨a,b,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn.2 hP1 p hp
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hpT)
  have hr := R p hp
  have hb := B20b p hp
  rw [partialU_congr heGVV hp,heGVV hp,partialV_congr heOV hp]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← ribLapse2_third_sub5 hsk.2.1 hlog3 hlogG3 hp,
      ribLapse2_commute_third5 hsk.2.1 (hlog3.sub hlogG3) hp hcl]
    have hh := hr.1
    change |partialV G (partialU G (partialV G (logLapseError Ω c))) p| ≤ Qr*|p.1|^(c^2)*|p.2|^(-c^2-1) at hh
    exact regionI_higherCoefficient_transfer hQrQ
      (Real.rpow_nonneg (abs_nonneg p.1) _) (Real.rpow_nonneg (abs_nonneg p.2) _) hh
  · intro hdg
    refine ⟨?_,hr.2.1 hdg⟩
    have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    rw [eq]
    exact Z p.1 (eq ▸ hp)
  · exact hr.2.2.1.trans (mul_le_mul_of_nonneg_right hQrQ (by positivity))
  · change |partialV G (partialV G Ω) p-partialV G (partialV G (lapse c)) p| ≤ QB*(|p.1|/|p.2|)^(2*c^2+3/2) at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hQBQ (by positivity))

end CriticalCollapse.Ria279
