module

public import CriticalCollapse.Proofs.Ria279.C3ScalarAlgebra
public import CriticalCollapse.Proofs.Ria279.C3Groups
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSecondSource
public import CriticalCollapse.Proofs.Ria279.LapseRestriction

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3R, scalar groups (a),(b) (RI-GAPS-B L196–215):
the actual source scalar cancellation terms have the third-radius weight,
with every scalar second-derivative estimate proved from H/U/P1. -/
theorem ribC3r_scalarGroups_source {Λ c K C uIn : ℝ}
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
    let CSa := C*(1+T)^2+T+T^2/2
    let CSb := C*(1+T)*(1+CA)+2*T*(1+CA)+2*CA
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |ribC3rScalarA D r φ c p| ≤ CSa*(|p.1|/|p.2|)^(c^2)*(|p.1|/|p.2|)^2 ∧
      |ribC3rScalarB D r φ c p| ≤ CSb*(|p.1|/|p.2|)^(c^2)*(|p.1|/|p.2|)^2 := by
  intro CG A B T L J CF CN CA CSa CSb D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := by dsimp [CA]; positivity
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have S := c2phiL_scalar_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have P2 := ribLapse2_crudeScalarSecond_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have C2 := c2phiMain_scalarSecondA_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  intro p hpD
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg hv]; linarith only [hpD.2.2.1]
  let X := (|p.1|/|p.2|)^(c^2)
  let G := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hGsq : |p.1| *|p.2| *G^2 = 1 := by
    dsimp only [G]
    rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hU.le hV.le)]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hU hV).ne'
  have hg := (E p hpD).1
  have hr0 : 0 ≤ r p := by linarith only [hg.2.2.2.2.1,hpD.2.2.1]
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hg.2.2.2.2.2.1,hv,hpD.2.1]
  have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
  have hmC := mul_le_mul_of_nonneg_right hC (show 0 ≤ |p.1|^2*X by positivity)
  have hsmallp : |p.1|^2*X ≤ 1 := by nlinarith only [hmC,hsm]
  have hsmallr : (r p)^2*X ≤ 1 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr0 hRU 2) hX).trans hsmallp
  have hGV := (c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])).1
  obtain ⟨hw1,hw2,hw3⟩ := ribC3r_weightComparisons hr0 hU hV hRU hG hGV hGsq
  have hp0 := hp p hpD
  have he0 := (hrr p hpD).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0)
  have ha := (S p hpD).2
  change |partialV D φ p| ≤ (1+T)*|p.1*p.2|^(-(1:ℝ)/2) at ha
  rw [abs_mul] at ha
  have hh := P2 p hpD
  have hA := (E p hpD).2.2.2.2.2.1
  change |partialV D (fun q => φ q-phi c q) p| ≤ T*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) at hA
  rw [c2phiL_scalar_weight hU hV] at hA
  have hF := C2 p hpD
  change |partialV D (partialV D (fun q => φ q-phi c q)) p| ≤ CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) at hF
  have heT := c2phiMain_T_weight (d := c^2) hU hV
  have hF' : |partialV D (partialV D (fun q => φ q-phi c q)) p| ≤ CA*r p*X/|p.2| := by
    rw [show CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) = CA*r p*(|p.1|^(c^2)*|p.2|^(-c^2-1)) by ring,heT] at hF
    convert hF using 1; ring
  have hbg : |partialV D (phi c) p| ≤ G := by
    rw [Model2.partialV_subset hD0 hs.2.1 hpD (hg2.differentiableOn (by norm_num) p (hD0 hpD))]
    have hh := (GarfEight.garfEight_sourceBounds c (show |c| ≤ 1 from abs_le.mpr
      ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) (hD0 hpD)).2.1
    simpa only [abs_mul] using hh
  have hrG : |radius p| ≤ 2*r p := by
    rw [abs_of_nonneg (garfExact_radius_sign (hD0 hpD)).1]
    exact hg.2.2.2.2.2.2.2
  have hh' := ribC3r_scalarGroups hr0 hV hG hX hC0 hT
    (show 0 ≤ 1+T by positivity) (show 0 ≤ 1+CA by positivity) hCA
    hw1 hw2 hw3 hsmallr hp0 (by nlinarith only [he0]) ha hh hbg
    (by convert hA using 1; ring) hF' hrG
  exact hh'

end CriticalCollapse.Ria279
