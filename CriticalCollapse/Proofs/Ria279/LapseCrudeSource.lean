module

public import CriticalCollapse.Proofs.Ria279.LapseB20Source
public import CriticalCollapse.Proofs.Ria279.LapseCrudeAlgebra
public import CriticalCollapse.Proofs.Ria279.LapseRestriction

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2, crude B20 forms (RI-GAPS-B L181–182):
both actual second outgoing lapse derivatives obey the source weights;
only the source U-star condition |uIn|<=1 is used in addition to H/U/P1. -/
theorem ribLapse2_crudeLapse_source {Λ c K C uIn : ℝ}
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
    let QΩ := C*(Q20+(1+L)^2)
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ Q20/|p.2|^2 ∧
      |partialV D (partialV D Ω) p| ≤ QΩ*|p.1|^(c^2)*|p.2|^(-c^2-2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 QΩ D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := by dsimp [CA]; positivity
  have hCL : 0 ≤ CL := by dsimp [CL]; positivity
  have hQ : 0 ≤ Q19 := by dsimp [Q19]; positivity
  have H := ribLapse2_B20a_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have O := c2phiL_lapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG0 : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D0 :=
    hG0.2.2.1.log (fun q hq => (hG0.2.2.2.2.2.1 q hq).ne')
  have hlogG := hlogG0.mono hD0
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩
  intro p hpD
  have hv : p.2 < 0 := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hv,abs_of_neg hpD.2.1]; linarith only [hpD.2.2.1]
  have hU1 : |p.1| ≤ 1 := (by
    rw [abs_of_neg hpD.2.1,abs_of_neg huIn]
    linarith only [hpD.1] : |p.1| ≤ |uIn|).trans hunit
  have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
  have hmC := mul_le_mul_of_nonneg_right hC (show 0 ≤ |p.1|^2*(|p.1|/|p.2|)^(c^2) by positivity)
  have hsmallp : |p.1|^2*(|p.1|/|p.2|)^(c^2) ≤ 1 := by nlinarith only [hmC,hsm]
  have he := ribLapse2_second_sub hs.2.1 hlog hlogG hpD
  change partialV D (partialV D (logLapseError Ω c)) p = _ at he
  have herr := (H p hpD).2
  change |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤ 4*Q19*(|p.1|/|p.2|)^(c^2+1) at herr
  rw [he] at herr
  have hbg : |partialV D (partialV D (fun q => Real.log (lapse c q))) p| ≤ 1/|p.2|^2 := by
    rw [ribLapse2_second_restrict hD0 hs.2.1 hG0.2.1 hlogG0 hpD]
    have hh := (GarfEight.garfEight_sourceBounds c hcabs (hD0 hpD)).2.2.2.2.2.2.2
    rw [Real.rpow_neg hV.le, Real.rpow_two] at hh
    simpa only [one_div] using hh
  have hfirst := (O p hpD).1
  change |partialV D (fun q => Real.log (Ω q)) p| ≤ (1+L)/|p.2| at hfirst
  have hA : 0 ≤ 4*Q19 := by nlinarith only [hQ]
  have hB : 0 ≤ 1+L := by linarith only [hL]
  have hh := ribLapse2_crude_pointwise
    (U := |p.1|) (V := |p.2|) (x := |p.1|/|p.2|) (d := c^2)
    (Λ := Λ) (C := C) (A := 4*Q19) (B := 1+L)
    (Ω := Ω p) (L := partialV D (fun q => Real.log (Ω q)) p)
    (Lv := partialV D (partialV D (fun q => Real.log (Ω q))) p)
    (LGv := partialV D (partialV D (fun q => Real.log (lapse c q))) p)
    (Ωvv := partialV D (partialV D Ω) p)
    hV hVU hU1 rfl (div_pos hU hV)
    hC0 hA hB hsmallp
    (hs.2.2.2.2.2.1 p hpD).le (hΩ p hpD) herr hbg hfirst
    (ribLapse2_second_formula hs.2.1 hs.2.2.1 (fun q hq => hs.2.2.2.2.2.1 q hq) hpD)
  refine ⟨hh.1,?_⟩
  calc
    _ ≤ C*(1+|Λ|/2+4*Q19+(1+L)^2)*(|p.1|/|p.2|)^(c^2)/|p.2|^2 := hh.2
    _ = QΩ*((|p.1|/|p.2|)^(c^2)/|p.2|^2) := by dsimp only [QΩ,Q20]; ring
    _ = QΩ*(|p.1|^(c^2)*|p.2|^(-c^2-2)) := by rw [ribLapse2_Tprime_weight hU hV]
    _ = _ := by rw [← mul_assoc]

end CriticalCollapse.Ria279
