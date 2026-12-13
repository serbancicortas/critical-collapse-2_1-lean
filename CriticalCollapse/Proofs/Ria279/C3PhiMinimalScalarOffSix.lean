module

public import CriticalCollapse.Proofs.Ria279.C3PhiThirdSourceSix
public import CriticalCollapse.Proofs.Ria279.C3PhiBackConversionSix
public import CriticalCollapse.Proofs.Ria279.C3PhiBoundarySourceSix
public import CriticalCollapse.Proofs.Ria279.C3PhiSourceContinuousSix
public import CriticalCollapse.Proofs.Ria279.C3PhiSourceRectangleSix
public import CriticalCollapse.Proofs.Ria279.C3PhiTriangleSix
public import CriticalCollapse.Proofs.Ria279.C3PhiLowerSourceSix
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.C3PhiRadiusSourceSix
public import CriticalCollapse.Proofs.Ria279.C2SecondSource
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3PHI, B23b off Gamma (RI-GAPS-B L306–325):
the source H contract gives the unweighted third scalar estimate with
no C4 premise, conditional only on the RIB-F2 predecessor conclusion. -/
theorem ribC3phi_scalarThird_off_source_of_inputs6 {Λ c K C Fbound uIn : ℝ}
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
    let QΩ := C*(Q20+(1+L)^2)
    let CU := (|Λ|/2)*C
    let AA := T+CA
    let CS := 4*J+1
    let CH1 := CU+4*J+2
    let CH2 := 6*(4*J)+2*CU*(4*J)+C3B+3*CU+4
    let Q1 := Fbound+CF+4*C+(4*C)*(4*J)
    let Q2 := 3*AA*C+2*AA*CL+2*T*CS*C+2*T*CL+T*QΩ
    let Q3 := AA+4*AA*CH1+2*T*CH2
    let Q := Q1+(|Λ|/4)*Q2+Q3
    let QC := 1+|Q|
    let BScalar := 8*QC+3*AA+2*(4*J)*AA+T*C3B+T*(4*J)+T
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D, p.1 < p.2 →
      |partialV D (partialV D (partialV D f)) p| ≤
        BScalar*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B QΩ CU AA CS CH1 CH2 Q1 Q2 Q3 Q QC BScalar D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  obtain ⟨hT,hL,hJ,hCF,hCN,hCA,hCU,h4J,hC3B,hCL,hQΩ,hAA⟩ :=
    ribC3phi_coefficientSigns6 Λ C hC0
  have HW := ribC3phi_weightedThird_source_of_inputs6 hΛ hc hc1 hK hC huIn hsmall hP1 hunit
    hs hΓ hp hq hrr hφ3 hΩ hFbound hF2
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  intro p hpD hlt
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr (hD0 hpD).2.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg (hD0 hpD).2]; linarith only [hlt]
  let X := (|p.1|/|p.2|)^(c^2)
  let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hZT : Z ≤ X/|p.2| := (le_div_iff₀ hV).2 ((ribB15_weights (d := c^2) hV hVU).2.2.1)
  obtain ⟨hrp,hRU,hsmallR,hsmall2,_hru,hrv,_hruv,hrvv,_hruvv,hrvvv,_hF0⟩ :=
    ribC3phi_radiusSource6 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ p hpD hlt
  change |partialV D (partialV D r) p| ≤ (4*J)*r p*X*|p.1|/|p.2| at hrvv
  change |partialV D (partialV D (partialV D r)) p| ≤ C3B*X*(|p.1|/|p.2|)^2 at hrvvv
  obtain ⟨_hFv,hf1,hf2,hfv,hfvv,_hOv,_hOvv⟩ :=
    ribC3phi_lowerSource6 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ p hpD
  change |f p| ≤ T*(r p)^3*Z at hf1
  change |f p| ≤ T*(r p)^2*Z*|p.2| at hf2
  change |partialV D f p| ≤ AA*(r p)^2*Z at hfv
  change |partialV D (partialV D f) p| ≤ AA*r p*X/|p.2| at hfvv
  let S := Real.sqrt (r p)
  have hS : 0 < S := Real.sqrt_pos.mpr hrp
  have hsq : S^2 = r p := Real.sq_sqrt hrp.le
  have h4 : S^4 = (r p)^2 := by rw [show S^4 = (S^2)^2 by ring,hsq]
  have h6 : S^6 = (r p)^3 := by rw [show S^6 = (S^2)^3 by ring,hsq]
  have hw : |partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
      (8*QC)*S*X*|p.1|/|p.2|^2 := by
    have hh := HW p hpD hlt
    change |partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
      (8*QC)*S*|p.1|^(c^2+1)*|p.2|^(-c^2-2) at hh
    rw [mul_assoc,← ribF2_finalWeight (d := c^2) hU hV] at hh
    convert hh using 1; ring
  have hQC : 0 ≤ QC := add_nonneg zero_le_one (abs_nonneg Q)
  have hh := ribC3phi_backConversion6 hS hU hV hVU (by simpa only [hsq] using hRU) hX hZ hZT
    (by simpa only [h4] using hsmallR) (by simpa only [hsq] using hsmall2) hT hAA
    (mul_nonneg (by norm_num) hQC) h4J hC3B
    (by simpa only [h6] using hf1) (by simpa only [h4] using hf2)
    (by simpa only [h4] using hfv) (by simpa only [hsq] using hfvv) hrv
    (by simpa only [hsq] using hrvv) hrvvv hw
    (sqrtProduct_thirdV5 hs.2.1 hs.2.2.2.1 hf3 hpD hrp)
  change |partialV D (partialV D (partialV D f)) p| ≤ BScalar*X*|p.1|/|p.2|^2 at hh
  rw [mul_assoc,← ribF2_finalWeight (d := c^2) hU hV]
  convert hh using 1; ring

end CriticalCollapse.Ria279
