module

public import CriticalCollapse.Proofs.Ria279.C3PhiSourceSix
public import CriticalCollapse.Proofs.Ria279.C3PhiCentreSix
public import CriticalCollapse.Proofs.Ria279.C3PhiCommuteSix
public import CriticalCollapse.Proofs.Ria279.F2ParentFive
public import CriticalCollapse.Proofs.Ria279.HigherSmoothFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c3-phi-estimates, first
clause (arXiv v1 L.1263): the actual weighted mixed fourth derivative on all
frozen Region I, with uniform constants/cutoff before initial time and
fields. Smoothness and all centre jets are derived from landed providers. -/
theorem mainPropositionRegionI_c3_phiWeighted6 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    ∀ p ∈ D, |partialU D (partialV D (partialV D (partialV D
      (fun q => Real.sqrt (r q)*(φ q-garfinklePhi c q))))) p| ≤
      Q*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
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
  let QΩ := C0*(Q20+(1+L)^2)
  let CU := (|Λ|/2)*C0
  let AA := T+CA
  let CS := 4*J+1
  let CH1 := CU+4*J+2
  let CH2 := 6*(4*J)+2*CU*(4*J)+C3B+3*CU+4
  let Q1 := Fbound+CF+4*C0+(4*C0)*(4*J)
  let Q2 := 3*AA*C0+2*AA*CL+2*T*CS*C0+2*T*CL+T*QΩ
  let Q3 := AA+4*AA*CH1+2*T*CH2
  let Q := Q1+(|Λ|/4)*Q2+Q3
  let QC := 1+|Q|
  let U0 := min UF (min UI US)
  let UT := bootstrapThreshold Λ (c^2) K
  let U := min U0 UT
  have hU : 0 < U := lt_min (lt_min hUF (lt_min hUI hUS)) (riaBc_threshold_positive hΛ hc hc1 hK)
  refine ⟨QC,add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg Q),U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata
  have huBase : uIn ∈ Ico (-U0) 0 := ⟨by have hh := min_le_left U0 UT; linarith only [huIn.1,hh],huIn.2⟩
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]
    have hh := min_le_right U0 UT
    linarith only [huIn.1,hh]
  have hIF : uIn ∈ Ico (-UF) 0 := ⟨by have hh := min_le_left UF (min UI US); linarith only [huBase.1,hh],huIn.2⟩
  have hII : uIn ∈ Ico (-UI) 0 := ⟨by have hh := (min_le_right UF (min UI US)).trans (min_le_left UI US); linarith only [huBase.1,hh],huIn.2⟩
  have hIS : uIn ∈ Ico (-US) 0 := ⟨by have hh := (min_le_right UF (min UI US)).trans (min_le_right UI US); linarith only [huBase.1,hh],huIn.2⟩
  have hF2 := HF uIn hIF Ω r φ hs hdata
  have hr4 : ContDiffOn ℝ 4 r D := (HS uIn hIS Ω r φ hs hdata).2.1.of_le (by norm_num)
  have hφ4 : ContDiffOn ℝ 4 φ D := (HS uIn hIS Ω r φ hs hdata).2.2.of_le (by norm_num)
  obtain ⟨hsk,hunit,hsmall,hP1,_hΩ3,hφ3,hΓ,hpR,hqR,hrrR,hΩR⟩ := HI uIn hII Ω r φ hs hdata
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK (by linarith only [hc])
  change ∀ p ∈ D, |partialV D (partialV D (scalarForcing D r c)) p| ≤
    Fbound*|p.1|^(c^2+1)*|p.2|^(-c^2-2) at hF2
  rw [heD] at hF2 hφ4 hr4 hdata ⊢
  let G := regionK (c^2) K uIn
  have H := ribC3phi_weightedSource_of_inputs6 hΛ hc hc1 hK hC0 huIn.2 hsmall hP1 hunit
    hsk hΓ hpR hqR hrrR hφ3 hΩR hFbound.le hF2
  have hD0 : G ⊆ D0 := regionK_subset_D0 hK
  have he : EqOn (fun q => φ q-garfinklePhi c q) (fun q => φ q-phi c q) G := by
    intro p hp
    dsimp only
    rw [GarfProv.phi_eq c (hD0 hp)]
  let f := fun q => φ q-phi c q
  have hf4 : ContDiffOn ℝ 4 f G := hφ4.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 4 (phi c) D0).mono hD0)
  have hpos (p : ℝ × ℝ) (hp : p ∈ G) (hlt : p.1 < p.2) : 0 < r p :=
    lt_of_le_of_ne (hdata.1 p hp).1 (fun hh => hlt.ne ((hdata.1 p hp).2.mp hh.symm))
  have hcentre : ∀ t, (t,t) ∈ G → r (t,t) = 0 ∧ partialV G r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  have JETS := (regionI_jetsAndSmoothness hΛ hc hc1 hK huIn.2 hcut hsk hpos hcentre).2.2.2.2
  have hev (j : ℕ) : EqOn ((partialV G)^[j] (fun q => φ q-garfinklePhi c q))
      ((partialV G)^[j] f) G := by
    induction j with
    | zero => exact he
    | succ j hj =>
      simp only [Function.iterate_succ_apply']
      exact fun q hq => partialV_congr hj hq
  have hj (t : ℝ) (ht : (t,t) ∈ G) (j : ℕ) (hj3 : j ≤ 3) :
      ((partialV G)^[j] f) (t,t) = 0 := by
    rw [← hev j ht]
    simpa only [Function.iterate_zero_apply,Nat.zero_add] using
      JETS t ⟨ht.1,ht.2.1⟩ 0 j (by omega)
  have hcl (p : ℝ × ℝ) (hp : p ∈ G) : p ∈ closure (interior G) := by
    obtain ⟨a,b,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn.2 hP1 p hp
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hpT)
  have hew : EqOn (fun q => Real.sqrt (r q)*(φ q-garfinklePhi c q))
      (fun q => Real.sqrt (r q)*f q) G := fun q hq => congrArg (fun x => Real.sqrt (r q)*x) (he hq)
  have hew1 : EqOn (partialV G (fun q => Real.sqrt (r q)*(φ q-garfinklePhi c q)))
      (partialV G (fun q => Real.sqrt (r q)*f q)) G := fun q hq => partialV_congr hew hq
  have hew2 : EqOn (partialV G (partialV G (fun q => Real.sqrt (r q)*(φ q-garfinklePhi c q))))
      (partialV G (partialV G (fun q => Real.sqrt (r q)*f q))) G := fun q hq => partialV_congr hew1 hq
  have hew3 : EqOn (partialV G (partialV G (partialV G (fun q => Real.sqrt (r q)*(φ q-garfinklePhi c q)))))
      (partialV G (partialV G (partialV G (fun q => Real.sqrt (r q)*f q)))) G := fun q hq => partialV_congr hew2 hq
  have E := c2phiE_source hΛ hc hc1 hK huIn.2 hC0 hsmall hP1 hsk hΓ hpR hqR hrrR hφ3 hΩR
  intro p hp
  rw [partialU_congr hew3 hp]
  by_cases hdg : p.1 = p.2
  · obtain ⟨a,b,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn.2 hP1 p hp
    have hrp : r p = 0 := (hdata.1 p hp).2.mpr hdg
    have hz (t : ℝ) (ht : t ∈ Icc a b) : f (t,t) = 0 ∧ partialV G f (t,t) = 0 ∧
        partialV G (partialV G f) (t,t) = 0 ∧ partialV G (partialV G (partialV G f)) (t,t) = 0 := by
      have htG : (t,t) ∈ G := htri ⟨ht.1,le_rfl,ht.2⟩
      have h0 := hj t htG 0 (by omega)
      have h1 := hj t htG 1 (by omega)
      have h2 := hj t htG 2 (by omega)
      have h3 := hj t htG 3 (by omega)
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using And.intro h0 ⟨h1,h2,h3⟩
    rw [ribC3phi_weightedFourth_centre6 hab hsk.2.1 (hr4.of_le (by norm_num)) hf4 htri
      (fun q hq => (E q (htri hq)).1.2.2.2.2.1) hz hpT hrp,hrp]
    simp only [abs_zero,Real.zero_rpow (by norm_num : (-(1:ℝ)/2) ≠ 0),mul_zero,zero_mul,le_refl]
  · have hlt := lt_of_le_of_ne hp.2.2.1 hdg
    have hrp := hpos p hp hlt
    have hw4 : ContDiffWithinAt ℝ 4 (fun q => Real.sqrt (r q)*f q) G p :=
      ((hr4 p hp).sqrt hrp.ne').mul (hf4 p hp)
    rw [ribC3phi_fourth_commute_local6 hsk.2.1 hcl hp hw4]
    have hh := H p hp hlt
    have hQC : Q ≤ QC := (le_abs_self Q).trans (le_add_of_nonneg_left zero_le_one)
    have hW : (|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 = |p.1|^(c^2+1)*|p.2|^(-c^2-2) :=
      ribF2_finalWeight (abs_pos.mpr hp.2.1.ne) (abs_pos.mpr (hD0 hp).2.ne)
    have hsqrt : (r p)^(-(1:ℝ)/2) = 1/Real.sqrt (r p) := by
      rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,Real.rpow_neg hrp.le,Real.sqrt_eq_rpow]
      simp only [one_div]
    calc
      _ ≤ Q*(|p.1|/|p.2|)^(c^2)*|p.1|/(Real.sqrt (r p)*|p.2|^2) := hh
      _ = Q*(1/Real.sqrt (r p))*((|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2) := by ring
      _ = Q*((r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) := by rw [hW,hsqrt]; ring
      _ ≤ QC*((r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) :=
        mul_le_mul_of_nonneg_right hQC (by positivity)
      _ = _ := by ring

end CriticalCollapse.Ria279
