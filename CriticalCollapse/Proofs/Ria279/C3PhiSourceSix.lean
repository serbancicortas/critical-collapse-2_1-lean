module

public import CriticalCollapse.Proofs.Ria279.C3PhiSignsSix
public import CriticalCollapse.Proofs.Ria279.C3PhiLowerSourceSix
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.C3PhiRadiusSourceSix
public import CriticalCollapse.Proofs.Ria279.C2SecondSource
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3PHI, P-G2 source assembly (RI-GAPS-B L254–303):
the actual weighted wave source estimate under H/U/P1, conditional only
on the verbatim RIB-F2 predecessor conclusion, with C(|Lambda|,C0). -/
theorem ribC3phi_weightedSource_of_inputs6 {Λ c K C Fbound uIn : ℝ}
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
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D, p.1 < p.2 →
      |partialV D (partialV D (partialU D (partialV D
        (fun q => Real.sqrt (r q)*f q)))) p| ≤
      Q*(|p.1|/|p.2|)^(c^2)*|p.1|/(Real.sqrt (r p)*|p.2|^2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CQl CSa CSb C3R C3B QΩ CU AA CS CH1 CH2 Q1 Q2 Q3 Q D f
  have hC0 : 0 ≤ C := by linarith only [hC]
  obtain ⟨hT,hL,hJ,hCF,hCN,hCA,hCU,h4J,hC3B,hCL,hQΩ,hAA⟩ :=
    ribC3phi_coefficientSigns6 Λ C hC0
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  intro p hpD hlt
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr (hD0 hpD).2.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg (hD0 hpD).2]; linarith only [hlt]
  let X := (|p.1|/|p.2|)^(c^2)
  let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  obtain ⟨hrp,hRU,hsmallR,hsmall2,hru,hrv,hruv,hrvv,hruvv,hrvvv,hF0⟩ :=
    ribC3phi_radiusSource6 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ p hpD hlt
  change |partialU D (partialV D r) p| ≤ CU*r p*X at hruv
  change |partialV D (partialV D r) p| ≤ 4*J*r p*X*|p.1|/|p.2| at hrvv
  change |partialU D (partialV D (partialV D r)) p| ≤ (4*J)*X*|p.1|/|p.2| at hruvv
  change |partialV D (partialV D (partialV D r)) p| ≤ C3B*X*(|p.1|/|p.2|)^2 at hrvvv
  change |scalarForcing D r c p| ≤ 4*C*(r p)^2*Z at hF0
  have hZT : Z ≤ X/|p.2| := by
    have hw := (ribB15_weights (d := c^2) hV hVU).2.2.1
    exact (le_div_iff₀ hV).2 hw
  obtain ⟨hFv,hf1,hf2,hfv,hfvv,hOv,hOvv⟩ :=
    ribC3phi_lowerSource6 hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ p hpD
  change |partialV D (scalarForcing D r c) p| ≤ CF*r p*X/|p.2| at hFv
  change |f p| ≤ T*(r p)^3*Z at hf1
  change |f p| ≤ T*(r p)^2*Z*|p.2| at hf2
  change |partialV D f p| ≤ AA*(r p)^2*Z at hfv
  change |partialV D (partialV D f) p| ≤ AA*r p*X/|p.2| at hfvv
  change |partialV D Ω p| ≤ CL*X/|p.2| at hOv
  change |partialV D (partialV D Ω) p| ≤ QΩ*X/|p.2|^2 at hOvv
  have hFvv : |partialV D (partialV D (scalarForcing D r c)) p| ≤ Fbound*X*|p.1|/|p.2|^2 := by
    have hh := hF2 p hpD
    rw [mul_assoc,← ribF2_finalWeight (d := c^2) hU hV] at hh
    convert hh using 1; ring
  have hh := ribC3phi_PG2_pointwise6 hs hD0 hcl hpD hlt hrp hU hV hVU hRU hX hZ hZT hsmallR hsmall2
    (show 0 ≤ 4*C by positivity) hCF hFbound hT hAA
    hC0 hCL hQΩ hCU h4J hC3B hF0 hFv hFvv hf1 hf2 hfv hfvv
    (by rw [abs_of_pos (hs.2.2.2.2.2.1 p hpD)]; exact hΩ p hpD)
    hOv hOvv hru hrv hruv hrvv
    hruvv hrvvv
  exact hh

end CriticalCollapse.Ria279
