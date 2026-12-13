module

public import CriticalCollapse.Proofs.Ria279.C3LapseSourceIdentityFive
public import CriticalCollapse.Proofs.Ria279.C3LapseBackgroundFive
public import CriticalCollapse.Proofs.Ria279.C2SecondSource
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3LAPSE, B24 weight conversion (RI-GAPS-B L334–346). -/
theorem ribC3lapse_weight {U V d : ℝ} (hU : 0 < U) (hV : 0 < V) :
    (U/V)^d/V^2 = U^d*V^(-d-2) := by
  have eV : V^(-d)/V^2 = V^(-d-2) := by rw [← Real.rpow_two,← Real.rpow_sub hV]
  rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (U^d) (V^d),← Real.rpow_neg hV.le]
  calc
    _ = U^d*(V^(-d)/V^2) := by ring
    _ = _ := by rw [eV]

/-- Graph node RIB-C3LAPSE, B24 (RI-GAPS-B L330–346): the actual
wave-source second derivative, conditional only on the scalar-third
predecessor bound, with all other inputs derived from H/U/P1. -/
theorem ribC3lapse_B24_source_of_inputs5 {Λ c K C Cphi uIn : ℝ}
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
    (hCphi : 0 ≤ Cphi)
    (hThird : ∀ p ∈ regionK (c^2) K uIn,
      |partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn)
        (partialV (regionK (c^2) K uIn) (fun q => φ q-phi c q))) p| ≤
      Cphi*|p.1|^(c^2+1)*|p.2|^(-c^2-2)) :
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
    let CB := 3*CN
    let C24 := CB*(1+T)+T+2*T*(1+CA)+2*CA+T*(1+Cphi)+Cphi+(|Λ|/2)*QΩ
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
        C24*(|p.1|/|p.2|)^(c^2)/|p.2|^2 := by
  intro CG A B T L J CF CN CA CL Q19 Q20 QΩ CB C24 D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := mul_nonneg (by norm_num) hCN
  have hCB : 0 ≤ CB := mul_nonneg (by norm_num) hCN
  have hCL : 0 ≤ CL := mul_nonneg hC0 (add_nonneg zero_le_one hL)
  have hQ19 : 0 ≤ Q19 := by dsimp [Q19]; positivity
  have hQ20 : 0 ≤ Q20 := add_nonneg (add_nonneg zero_le_one (div_nonneg (abs_nonneg Λ) (by norm_num))) (mul_nonneg (by norm_num) hQ19)
  have hQΩ : 0 ≤ QΩ := mul_nonneg hC0 (add_nonneg hQ20 (sq_nonneg _))
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have S := c2phiL_scalar_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have S2 := c2phiMain_scalarSecond_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have P2 := ribLapse2_crudeScalarSecond_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have O := ribLapse2_crudeLapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hg3 : ContDiffOn ℝ 3 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  let f := fun q => φ q-phi c q
  intro p hpD
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg hv]; linarith only [hpD.2.2.1]
  let X := (|p.1|/|p.2|)^(c^2)
  let G := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  have hX : 0 ≤ X := Real.rpow_nonneg (div_pos hU hV).le _
  have hG : 0 ≤ G := Real.rpow_nonneg (mul_pos hU hV).le _
  have hGsq : |p.1| *|p.2| *G^2 = 1 := by
    dsimp only [G]
    rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hU.le hV.le)]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hU hV).ne'
  have bw := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  have hg := (E p hpD).1
  have hr0 : 0 ≤ r p := by linarith only [hg.2.2.2.2.1,hpD.2.2.1]
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hg.2.2.2.2.2.1,hv,hpD.2.1]
  have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
  have hmC := mul_le_mul_of_nonneg_right hC (show 0 ≤ |p.1|^2*X by positivity)
  have hsmallU : |p.1|^2*X ≤ 1 := by nlinarith only [hmC,hsm]
  have hUG : 1 ≤ |p.1| *G := by
    have hx : 1 ≤ |p.1|/|p.2| := (one_le_div hV).2 hVU
    have hUG2 : |p.1| *G^2 = 1/|p.2| := by
      apply (eq_div_iff hV.ne').2
      nlinarith only [hGsq]
    have he : (|p.1| *G)^2 = |p.1|/|p.2| := by
      calc
        _ = |p.1| *(|p.1| *G^2) := by ring
        _ = _ := by rw [hUG2]; ring
    have hn : 0 ≤ |p.1| *G := mul_nonneg hU.le hG
    nlinarith only [hx,he,hn]
  have hXUG : X*|p.1| ≤ G := by
    have hx : X*|p.1| ≤ 1/|p.1| := (le_div_iff₀ hU).2 (by nlinarith only [hsmallU])
    have hg : 1/|p.1| ≤ G := (div_le_iff₀ hU).2 (by nlinarith only [hUG])
    exact hx.trans hg
  have bg := ribC3lapse_backgroundJets hs.2.1 hD0 hcl
    (show |c| ≤ 1 from abs_le.mpr ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) hpD
  have bφ := (S p hpD).2
  change |partialV D φ p| ≤ (1+T)*|p.1*p.2|^(-(1:ℝ)/2) at bφ
  rw [abs_mul] at bφ
  have bφ2 := P2 p hpD
  have bf3 := hThird p hpD
  have e3 := ribC3lapse_third_sub hs.2.1 hφ3 hg3 hpD
  change partialV D (partialV D (partialV D f)) p = _ at e3
  have bf3' : |partialV D (partialV D (partialV D f)) p| ≤ Cphi*X*|p.1|/|p.2|^2 := by
    rw [mul_assoc,← ribF2_finalWeight (d := c^2) hU hV] at bf3
    convert bf3 using 1; ring
  have bφ3 : |partialV D (partialV D (partialV D φ)) p| ≤ (1+Cphi)*G/|p.2|^2 := by
    have he : partialV D (partialV D (partialV D φ)) p =
        partialV D (partialV D (partialV D f)) p+partialV D (partialV D (partialV D (phi c))) p := by linarith only [e3]
    rw [he]
    have hh := (abs_add_le _ _).trans (add_le_add bf3' bg.2.2.2)
    have hm := mul_le_mul_of_nonneg_left hXUG (div_nonneg hCphi (sq_nonneg |p.2|))
    change |partialV D (partialV D (partialV D f)) p+
      partialV D (partialV D (partialV D (phi c))) p| ≤ Cphi*X*|p.1|/|p.2|^2+G/|p.2|^2 at hh
    have hm' : Cphi*X*|p.1|/|p.2|^2 ≤ Cphi*G/|p.2|^2 := by convert hm using 1 <;> ring
    apply hh.trans
    convert add_le_add_right hm' (G/|p.2|^2) using 1 <;> ring
  have s2 := S2 p hpD
  change |partialV D (partialV D f) p| ≤ CA*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
    |partialU D (partialV D (partialV D f)) p| ≤ CB*|p.1|^(c^2)*|p.2|^(-c^2-1) at s2
  have bt := c2phiMain_T_weight (d := c^2) hU hV
  have bfvv : |partialV D (partialV D f) p| ≤ CA*r p*X/|p.2| := by
    have hh := s2.1
    rw [mul_assoc,bt] at hh
    convert hh using 1; ring
  have bfuvv : |partialU D (partialV D (partialV D f)) p| ≤ CB*X/|p.2| := by
    have hh := s2.2
    rw [mul_assoc,bt] at hh
    convert hh using 1; ring
  have bfv := (E p hpD).2.2.2.2.2.1
  have bfuv := (E p hpD).2.2.2.2.2.2
  have bfu := ((E p hpD).2.2.2.2.1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)
  change |partialV D f p| ≤ T*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) at bfv
  change |partialU D (partialV D f) p| ≤ T*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) at bfuv
  change |partialU D f p| ≤ T*(r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) at bfu
  rw [c2phiL_scalar_weight hU hV] at bfv bfuv bfu
  have bΩ := (O p hpD).2
  change |partialV D (partialV D Ω) p| ≤ QΩ*|p.1|^(c^2)*|p.2|^(-c^2-2) at bΩ
  have bΩ' : |partialV D (partialV D Ω) p| ≤ QΩ*X/|p.2|^2 := by
    rw [mul_assoc,← ribC3lapse_weight hU hV] at bΩ
    convert bΩ using 1; ring
  exact ribC3lapse_pointwise hr0 hU hV hRU hX hG bw.1 hGsq hT
    (add_nonneg zero_le_one hT) (add_nonneg zero_le_one hCA) (add_nonneg zero_le_one hCphi)
    hCA hCB hCphi hQΩ bfuvv bφ bg.2.2.1 (by convert bfv using 1; ring)
    (by convert bfuv using 1; ring) bφ2 bg.2.1 bfvv (by convert bfu using 1; ring) bφ3 bg.1 bf3' bΩ'
    (ribC3lapse_waveSecond_source hs hD0 hφ3 hcl hpD)

end CriticalCollapse.Ria279
