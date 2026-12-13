module

public import CriticalCollapse.Proofs.Ria279.LapseCrudeSecondSource
public import CriticalCollapse.Proofs.Ria279.C2CrudeSource
public import CriticalCollapse.Proofs.Ria279.LapseCommute
public import CriticalCollapse.Proofs.Ria279.LapseSecondAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2, B19 clause (RI-GAPS-B L164–172):
the actual outgoing derivative of the lapse-wave difference has the
T weight on all Region I. The scalar second derivative and every
crude input are proved, with constants depending only on |Lambda|,C0. -/
theorem ribLapse2_B19_source {Λ c K C uIn : ℝ}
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
      |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤
        Q19*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  intro CG A B T L J CF CN CA CL Q19 D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := mul_nonneg (by norm_num) hCN
  have hCL : 0 ≤ CL := mul_nonneg hC0 (add_nonneg (by norm_num) hL)
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have S := c2phiL_scalar_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have O := c2phiL_lapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have Crude := ribLapse2_crudeScalarSecond_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have C2 := c2phiMain_scalarSecondA_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  let f := fun q => φ q-phi c q
  have eU : EqOn (partialU D (phi c)) (partialU D0 (phi c)) D := fun q hqD =>
    Model2.partialU_subset hD0 hs.2.1 hqD (hg2.differentiableOn (by norm_num) q (hD0 hqD))
  have eV : EqOn (partialV D (phi c)) (partialV D0 (phi c)) D := fun q hqD =>
    Model2.partialV_subset hD0 hs.2.1 hqD (hg2.differentiableOn (by norm_num) q (hD0 hqD))
  intro p hpD
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg hv]; linarith only [hpD.2.2.1]
  let X := (|p.1|/|p.2|)^(c^2)
  let G := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have heZ : Z = X*G := c2phiL_scalar_weight hU hV
  have hGsq : |p.1| *|p.2| *G^2 = 1 := by
    dsimp only [G]
    rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hU.le hV.le)]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hU hV).ne'
  have hg := (E p hpD).1
  have hr0 := (hdata.1 p hpD).1
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hg.2.2.2.2.2.1,hv,hpD.2.1]
  have bg := GarfEight.garfEight_sourceBounds c (show |c| ≤ 1 from abs_le.mpr
    ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) (hD0 hpD)
  have hbg := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  have eUV : partialU D (partialV D (phi c)) p = partialU D0 (partialV D0 (phi c)) p := by
    rw [partialU_congr eV hpD]
    exact Model2.partialU_subset hD0 hs.2.1 hpD (differentiableWithinAt_partialV hg2 hG0.2.1 (hD0 hpD))
  have hgu : |partialU D (phi c) p| ≤ 1/|p.1| := by rw [eU hpD]; simpa only [Real.rpow_neg_one,one_div] using bg.1
  have hguv : |partialU D (partialV D (phi c)) p| ≤ G/|p.1| := by rw [eUV,← hbg.2.2.1]; exact bg.2.2.1
  have heWeight : |p.1|^(c^2)*|p.2|^(-c^2-1) = X/|p.2| := c2phiMain_T_weight hU hV
  have hc2 := C2 p hpD
  change |partialV D (partialV D f) p| ≤ CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) at hc2
  have hc2' : |partialV D (partialV D f) p| ≤ CA*r p*X/|p.2| := by
    rw [show CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) = CA*r p*(|p.1|^(c^2)*|p.2|^(-c^2-1)) by ring,heWeight] at hc2
    convert hc2 using 1; ring
  have hpvv := Crude p hpD
  change |partialV D (partialV D φ) p| ≤ (1+CA)*G/|p.2| at hpvv
  have huvf := (E p hpD).2.2.2.2.2.2
  have ha := (E p hpD).2.2.2.2.2.1
  have hb := (E p hpD).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)
  change |partialU D (partialV D f) p| ≤ T*r p*Z at huvf
  change |partialV D f p| ≤ T*(r p)^2*Z at ha
  change |partialU D f p| ≤ T*(r p*Z*|p.2|) at hb
  rw [heZ] at huvf ha hb
  have huvf' : |partialU D (partialV D f) p| ≤ T*r p*X*G := by convert huvf using 1; ring
  have ha' : |partialV D f p| ≤ T*(r p)^2*X*G := by convert ha using 1; ring
  have hb' : |partialU D f p| ≤ T*r p*X*G*|p.2| := by convert hb using 1; ring
  have hpv := (S p hpD).2
  change |partialV D φ p| ≤ (1+T)*|p.1*p.2|^(-(1:ℝ)/2) at hpv
  rw [abs_mul] at hpv
  have hΩv := (O p hpD).2
  change |partialV D Ω p| ≤ CL*|p.1|^(c^2)*|p.2|^(-c^2-1) at hΩv
  rw [show CL*|p.1|^(c^2)*|p.2|^(-c^2-1) = CL*(|p.1|^(c^2)*|p.2|^(-c^2-1)) by ring,heWeight] at hΩv
  have hΩv' : |partialV D Ω p| ≤ CL*X/|p.2| := by convert hΩv using 1; ring
  obtain ⟨a,b,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 p hpD
  have hcl : p ∈ closure (interior D) :=
    (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hpT)
  have hh := ribLapse2_pointwise (R := r p) (U := |p.1|) (V := |p.2|)
    (X := X) (G := G) (CE := T) (CV := 1+T) (C2 := 1+CA) (CA := CA) (CL := CL) (Λ := Λ)
    hU hV hr0 hRU hX hG hGsq hT (add_nonneg (by norm_num) hT)
    (add_nonneg (by norm_num) hCA) hCA hCL huvf' hpv hguv ha' hb' hpvv hgu hc2' hΩv'
    (ribLapse2_waveDerivative hs hD0 hφ3 hpD hcl)
  change |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤ Q19*X/|p.2| at hh
  calc
    _ ≤ Q19*X/|p.2| := hh
    _ = _ := by rw [show Q19*X/|p.2| = Q19*(X/|p.2|) by ring,← heWeight]; ring

end CriticalCollapse.Ria279
