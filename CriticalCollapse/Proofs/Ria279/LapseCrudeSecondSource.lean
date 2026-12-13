module

public import CriticalCollapse.Proofs.Ria279.C2SecondA
public import CriticalCollapse.Proofs.Ria279.C2CrudeSource

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2, crude scalar-second input P2
(RI-GAPS-B L118–120): the actual second outgoing scalar derivative
has its background weight, derived from C2a and source smallness. -/
theorem ribLapse2_crudeScalarSecond_source {Λ c K C uIn : ℝ}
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
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |partialV D (partialV D φ) p| ≤ (1+CA)*((|p.1| *|p.2|)^(-(1:ℝ)/2))/|p.2| := by
  intro CG A B T L J CF CN CA D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := by dsimp [CA]; positivity
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have C2 := c2phiMain_scalarSecondA_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hGS := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  let f := fun q => φ q-phi c q
  have eV : EqOn (partialV D (phi c)) (partialV D0 (phi c)) D := fun q hqD =>
    Model2.partialV_subset hD0 hs.2.1 hqD (hg2.differentiableOn (by norm_num) q (hD0 hqD))
  have efV : EqOn (partialV D f) (fun q => partialV D φ q-partialV D (phi c) q) D := by
    intro q hqD
    exact partialV_sub (hs.2.1 q hqD) (hs.2.2.2.2.1.differentiableOn (by norm_num) q hqD)
      (hGS.2.2.2.2.1.differentiableOn (by norm_num) q hqD)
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
  have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
  have hmC := mul_le_mul_of_nonneg_right hC (show 0 ≤ |p.1|^2*X by positivity)
  have hsmallp : |p.1|^2*X ≤ 1 := by nlinarith only [hmC,hsm]
  have hZV := (ribB15_weights (d := c^2) hV hVU).2.2.1
  have hs2 : r p*|p.1| *Z*|p.2| ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hZV (show 0 ≤ r p*|p.1| by positivity)
    have hm := mul_le_mul_of_nonneg_right hRU (show 0 ≤ |p.1| *X by positivity)
    nlinarith only [hh,hm,hsmallp]
  have hRX : r p*X ≤ G := by
    rw [heZ] at hs2
    have hm := mul_le_mul_of_nonneg_right hs2 hG
    have he : r p*|p.1| *(X*G)*|p.2| *G = (r p*X)*(|p.1| *|p.2| *G^2) := by ring
    rw [he,hGsq,mul_one,one_mul] at hm
    exact hm
  have bg := GarfEight.garfEight_sourceBounds c (show |c| ≤ 1 from abs_le.mpr
    ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) (hD0 hpD)
  have hbg := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  have eVV : partialV D (partialV D (phi c)) p = partialV D0 (partialV D0 (phi c)) p := by
    rw [partialV_congr eV hpD]
    exact Model2.partialV_subset hD0 hs.2.1 hpD (differentiableWithinAt_partialV hg2 hG0.2.1 (hD0 hpD))
  have hgvv : |partialV D (partialV D (phi c)) p| ≤ G/|p.2| := by rw [eVV,← hbg.2.2.2]; exact bg.2.2.2.1
  have heWeight : |p.1|^(c^2)*|p.2|^(-c^2-1) = X/|p.2| := c2phiMain_T_weight hU hV
  have hc2 := C2 p hpD
  change |partialV D (partialV D f) p| ≤ CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) at hc2
  have hc2' : |partialV D (partialV D f) p| ≤ CA*r p*X/|p.2| := by
    rw [show CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) = CA*r p*(|p.1|^(c^2)*|p.2|^(-c^2-1)) by ring,heWeight] at hc2
    convert hc2 using 1; ring
  have heVV : partialV D (partialV D f) p = partialV D (partialV D φ) p-partialV D (partialV D (phi c)) p := by
    rw [partialV_congr efV hpD,partialV_sub (hs.2.1 p hpD)
      (differentiableWithinAt_partialV hs.2.2.2.2.1 hs.2.1 hpD)
      (differentiableWithinAt_partialV hGS.2.2.2.2.1 hs.2.1 hpD)]
  have hpvv : |partialV D (partialV D φ) p| ≤ (1+CA)*G/|p.2| := by
    have ee : partialV D (partialV D φ) p = partialV D (partialV D f) p+partialV D (partialV D (phi c)) p := by linarith only [heVV]
    rw [ee]
    have hh := (abs_add_le _ _).trans (add_le_add hc2' hgvv)
    have hm := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRX hV.le) hCA
    calc
      _ ≤ CA*r p*X/|p.2|+G/|p.2| := hh
      _ = CA*(r p*X/|p.2|)+G/|p.2| := by ring
      _ ≤ CA*(G/|p.2|)+G/|p.2| := add_le_add hm le_rfl
      _ = _ := by ring
  exact hpvv

end CriticalCollapse.Ria279
