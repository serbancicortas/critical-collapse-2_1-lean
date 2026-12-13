module

public import CriticalCollapse.Proofs.Ria279.C3PhiNumeratorFive
public import CriticalCollapse.Proofs.Ria279.C3RootFive
public import CriticalCollapse.Proofs.Ria279.C2SecondSource
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3PHI, quantitative numerator (RI-GAPS-B L306–323):
all terms of the twice commuted wave equation have T2 weight under H,
conditional only on the verbatim RIB-F2 pointwise predecessor bound. -/
theorem ribC3phi_numerator_source_of_inputs5 {Λ c K C Fbound uIn : ℝ}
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
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2))
    (hFbound : 0 ≤ Fbound)
    (hF2 : ∀ p ∈ regionK (c^2) K uIn,
      |partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn)
        (scalarForcing (regionK (c^2) K uIn) r c)) p| ≤
        Fbound*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) :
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
    let CQl := 4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2
    let CSa := C*(1+T)^2+T+T^2/2
    let CSb := C*(1+T)*(1+CA)+2*T*(1+CA)+2*CA
    let C3R := CSa+2*CSb+CQl
    let C3B := 1+|C3R|
    let CB := 3*CN
    let CU := (|Λ|/2)*C
    let N := Fbound+5*CB+4*(4*J)*T+2*CU*CA+J*T+C3B*T
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D,
      |partialV D (partialV D (scalarForcing D r c)) p-
        5*partialV D r p*partialU D (partialV D (partialV D f)) p-
        4*partialV D (partialV D r) p*partialU D (partialV D f) p-
        2*partialU D (partialV D r) p*partialV D (partialV D f) p-
        partialU D (partialV D (partialV D r)) p*partialV D f p-
        partialV D (partialV D (partialV D r)) p*partialU D f p| ≤
      N*(|p.1|/|p.2|)^(c^2)*|p.1|/|p.2|^2 := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B CB CU N D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := mul_nonneg (by norm_num) hCN
  have hCB : 0 ≤ CB := mul_nonneg (by norm_num) hCN
  have hCU : 0 ≤ CU := mul_nonneg (div_nonneg (abs_nonneg Λ) (by norm_num)) hC0
  have h4J : 0 ≤ 4*J := mul_nonneg (by norm_num) hJ
  have hC3B : 0 ≤ C3B := add_nonneg zero_le_one (abs_nonneg C3R)
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R := c2phiL_radius_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R3 := ribC3r_source5 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have S2 := c2phiMain_scalarSecond_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  intro p hpD
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg hv]; linarith only [hpD.2.2.1]
  let X := (|p.1|/|p.2|)^(c^2)
  let G := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  have hX : 0 ≤ X := Real.rpow_nonneg (div_pos hU hV).le _
  have hG : 0 ≤ G := Real.rpow_nonneg (mul_pos hU hV).le _
  have bw := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  have hg := (E p hpD).1
  have hr0 : 0 ≤ r p := by linarith only [hg.2.2.2.2.1,hpD.2.2.1]
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hg.2.2.2.2.2.1,hv,hpD.2.1]
  have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
  have hmC := mul_le_mul_of_nonneg_right hC (show 0 ≤ |p.1|^2*X by positivity)
  have hsmallU : |p.1|^2*X ≤ 1 := by nlinarith only [hmC,hsm]
  have hsmallR : (r p)^2*X ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hRU 2) hX).trans hsmallU
  have hrv : |partialV D r p| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hg.1])]
    linarith only [hg.2.1]
  have heX : (|p.1|/|p.2|)^(c^2+1) = X*|p.1|/|p.2| := by
    rw [Real.rpow_add_one (div_pos hU hV).ne']; ring
  have hRpoint := R p hpD
  change |partialU D (partialV D (partialV D r)) p| ≤ J*(|p.1|/|p.2|)^(c^2+1) ∧
    |partialV D (partialV D r) p| ≤ 4*J*r p*(|p.1|/|p.2|)^(c^2+1) at hRpoint
  rw [heX] at hRpoint
  have hruvv : |partialU D (partialV D (partialV D r)) p| ≤ J*X*|p.1|/|p.2| := by convert hRpoint.1 using 1; ring
  have hrvv : |partialV D (partialV D r) p| ≤ 4*J*r p*X*|p.1|/|p.2| := by convert hRpoint.2 using 1; ring
  have hR3 := R3 p hpD
  change |partialV D (partialV D (partialV D r)) p| ≤ C3R*|p.1|^(c^2+2)*|p.2|^(-c^2-2) at hR3
  have hR3' := regionI_higherCoefficient_enlarge
    (Real.rpow_nonneg (abs_nonneg p.1) _) (Real.rpow_nonneg (abs_nonneg p.2) _) hR3
  have hweight : |p.1|^(c^2+2)*|p.2|^(-c^2-2) = X*(|p.1|/|p.2|)^2 := by
    dsimp only [X]
    calc
      _ = (|p.1|/|p.2|)^(c^2+2) := by
        rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le,show -(c^2+2) = -c^2-2 by ring]
      _ = _ := by rw [Real.rpow_add (div_pos hU hV),Real.rpow_two]
  have hrvvv : |partialV D (partialV D (partialV D r)) p| ≤ C3B*X*(|p.1|/|p.2|)^2 := by
    calc
      _ ≤ C3B*|p.1|^(c^2+2)*|p.2|^(-c^2-2) := hR3'
      _ = _ := by rw [mul_assoc,hweight]; ring
  have S := S2 p hpD
  change |partialV D (partialV D f) p| ≤ CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
    |partialU D (partialV D (partialV D f)) p| ≤ CB*|p.1|^(c^2)*|p.2|^(-c^2-1) at S
  have hfv := (E p hpD).2.2.2.2.2.1
  have hfuv := (E p hpD).2.2.2.2.2.2
  have hfu := ((E p hpD).2.2.2.2.1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)
  change |partialV D f p| ≤ T*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) at hfv
  change |partialU D (partialV D f) p| ≤ T*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) at hfuv
  change |partialU D f p| ≤ T*(r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) at hfu
  rw [c2phiL_scalar_weight hU hV] at hfv hfuv hfu
  have hruv : |partialU D (partialV D r) p| ≤ CU*r p*X := by
    have he : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by linear_combination (hs.2.2.2.2.2.2 p hpD).2.1/2
    rw [he,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (hs.2.2.2.2.2.1 p hpD),abs_of_nonneg hr0]
    have hm := mul_le_mul_of_nonneg_left (hΩ p hpD) (show 0 ≤ (|Λ|/2)*r p by positivity)
    dsimp only [CU]
    nlinarith only [hm]
  have hFpoint := hF2 p hpD
  have hfweight := ribF2_finalWeight (d := c^2) hU hV
  have hFpoint' : |partialV D (partialV D (scalarForcing D r c)) p| ≤ Fbound*X*|p.1|/|p.2|^2 := by
    rw [mul_assoc,← hfweight] at hFpoint
    convert hFpoint using 1; ring
  have hTweight := c2phiMain_T_weight (d := c^2) hU hV
  have hC2a : |partialV D (partialV D f) p| ≤ CA*r p*X/|p.2| := by
    have hh := S.1
    rw [mul_assoc,hTweight] at hh
    convert hh using 1; ring
  have hC2b : |partialU D (partialV D (partialV D f)) p| ≤ CB*X/|p.2| := by
    have hh := S.2
    rw [mul_assoc,hTweight] at hh
    convert hh using 1; ring
  exact ribC3phi_numerator_bound hr0 hU hV hVU hRU hX hG bw.1 hT hFbound hCB h4J hCU hCA hJ hC3B
    hsmallR hsmallU hFpoint' hrv hC2b hrvv (by convert hfuv using 1; ring) hruv hC2a hruvv
    (by convert hfv using 1; ring) hrvvv (by convert hfu using 1; ring) rfl

end CriticalCollapse.Ria279
