module

public import CriticalCollapse.Proofs.Ria279.C3RootFive
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.C3RootFive
public import CriticalCollapse.Proofs.Ria279.C2SecondSource
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3PHI, radius inputs for P-G2 (RI-GAPS-B
L270–280): all actual radius jets and small geometric weights, with
constants depending only on |Lambda| and C0, under the source contract. -/
theorem ribC3phi_radiusSource6 {Λ c K C uIn : ℝ}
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
    let CQl := 4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2
    let CSa := C*(1+T)^2+T+T^2/2
    let CSb := C*(1+T)*(1+CA)+2*T*(1+CA)+2*CA
    let C3R := CSa+2*CSb+CQl
    let C3B := 1+|C3R|
    let CU := (|Λ|/2)*C
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, p.1 < p.2 →
      let X := (|p.1|/|p.2|)^(c^2)
      let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
      0 < r p ∧ r p ≤ |p.1| ∧ (r p)^2*X ≤ 1 ∧ r p*|p.1| *Z*|p.2| ≤ 1 ∧
      |partialU D r p| ≤ 1 ∧ |partialV D r p| ≤ 1 ∧
      |partialU D (partialV D r) p| ≤ CU*r p*X ∧
      |partialV D (partialV D r) p| ≤ 4*J*r p*X*|p.1|/|p.2| ∧
      |partialU D (partialV D (partialV D r)) p| ≤ (4*J)*X*|p.1|/|p.2| ∧
      |partialV D (partialV D (partialV D r)) p| ≤ C3B*X*(|p.1|/|p.2|)^2 ∧
      |scalarForcing D r c p| ≤ 4*C*(r p)^2*Z := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B CU D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := mul_nonneg (by norm_num) hCN
  have hCU : 0 ≤ CU := mul_nonneg (div_nonneg (abs_nonneg Λ) (by norm_num)) hC0
  have h4J : 0 ≤ 4*J := mul_nonneg (by norm_num) hJ
  have hC3B : 0 ≤ C3B := add_nonneg zero_le_one (abs_nonneg C3R)
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R := c2phiL_radius_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R3 := ribC3r_source5 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  intro p hpD hlt X Z
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg hv]; linarith only [hpD.2.2.1]
  let G := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  have hX : 0 ≤ X := Real.rpow_nonneg (div_pos hU hV).le _
  have hG : 0 ≤ G := Real.rpow_nonneg (mul_pos hU hV).le _
  have bw := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  have hg := (E p hpD).1
  have hrp : 0 < r p := lt_of_le_of_ne (hdata.1 p hpD).1
    (fun he => hlt.ne ((hdata.1 p hpD).2.mp he.symm))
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
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hZT : Z ≤ X/|p.2| := by
    rw [show Z = X*G by exact c2phiL_scalar_weight hU hV]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left bw.1 hX
  obtain ⟨_,_,hZV,_⟩ := ribB15_weights (d := c^2) hV hVU
  have hsmall2 : r p*|p.1| *Z*|p.2| ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hZV (show 0 ≤ r p*|p.1| by positivity)
    have h2 := mul_le_mul_of_nonneg_right hRU (show 0 ≤ |p.1| *X by positivity)
    nlinarith only [h1,h2,hsmallU]
  have hru : |partialU D r p| ≤ 1 := by
    rw [abs_of_nonpos (by linarith only [hg.2.2.1])]
    linarith only [hg.2.2.2.1]
  have hruv : |partialU D (partialV D r) p| ≤ CU*r p*X := by
    have he : partialU D (partialV D r) p = (Λ/2)*Ω p*r p := by
      linear_combination (hs.2.2.2.2.2.2 p hpD).2.1/2
    rw [he,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (hs.2.2.2.2.2.1 p hpD),abs_of_nonneg hr0]
    have hm := mul_le_mul_of_nonneg_left (hΩ p hpD) (show 0 ≤ (|Λ|/2)*r p by positivity)
    dsimp only [CU]
    nlinarith only [hm]
  have hruvv' : |partialU D (partialV D (partialV D r)) p| ≤ (4*J)*X*|p.1|/|p.2| :=
    hruvv.trans (by
      have hn : 0 ≤ J*X*|p.1|/|p.2| := by positivity
      calc
        _ ≤ 4*(J*X*|p.1|/|p.2|) := le_mul_of_one_le_left hn (by norm_num)
        _ = _ := by ring)
  exact ⟨hrp,hRU,hsmallR,hsmall2,hru,hrv,hruv,hrvv,hruvv',hrvvv,(E p hpD).2.1⟩

end CriticalCollapse.Ria279
