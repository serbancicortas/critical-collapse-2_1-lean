module

public import CriticalCollapse.Proofs.Ria279.C3LapseAlgebra
public import CriticalCollapse.Proofs.Ria279.C3Groups
public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.C3LapseTransfer
public import CriticalCollapse.Proofs.Ria279.C3LapseInputsCX279N

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3R, scalar coefficient scaling (RI-GAPS-B L205–216). -/
theorem ribC3r_four_nonneg5 (a : ℝ) (ha : 0 ≤ a) : 0 ≤ 4*a :=
  mul_nonneg (by norm_num) ha

/-- Graph node RIB-C3R, the lapse weight regrouping (RI-GAPS-B L205–216). -/
theorem ribC3r_lapseWeightAssoc5 (a b c d e : ℝ) :
    (a*b)*(c*d/e) = a*b*c*d/e := by ring

/-- Graph node RIB-C3R, the second lapse weight regrouping (RI-GAPS-B L205–216). -/
theorem ribC3r_lapseWeightAssoc525 (a b c d : ℝ) :
    a*(b*c/d) = a*b*c/d := by ring

/-- Graph node RIB-C3R, P-B21 lapse groups from pointwise source inputs
(RI-GAPS-B L205–216). -/
theorem ribC3r_lapseGroups_of_inputs5 {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    {c : ℝ} {p : ℝ × ℝ} {Λ C J L Q19 Q20 U V X : ℝ}
    (hr0 : 0 ≤ r p) (hV : 0 < V) (hVU : V ≤ U) (hRU : r p ≤ U) (hX : 1 ≤ X)
    (hC : 0 ≤ C) (hJ : 0 ≤ 4*J) (hL : 0 ≤ 1+L) (hQ20 : 0 ≤ Q20) (hQ19 : 0 ≤ 4*Q19)
    (hp : |partialV D r p-1/2| ≤ C*(r p)^2*X)
    (hrvv : |partialV D (partialV D r) p| ≤ 4*J*r p*X*U/V)
    (hl : |partialV D (fun q => Real.log (Ω q)) p| ≤ (1+L)/V)
    (hlv : |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ Q20/V^2)
    (herr : |partialV D (partialV D (fun q => Real.log (Ω q))) p-
      partialV D (partialV D (fun q => Real.log (lapse c q))) p+Λ/2| ≤ 4*Q19*X*U/V) :
    |ribC3rLapse D Ω r c p| ≤
      (4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2)*X*(U/V)^2 := by
  have hh := ribC3r_lapseGroups hr0 hV hVU hRU hX hC hJ hL hQ20 hQ19
    hp hrvv hl hlv herr
  simpa only [ribC3rLapse] using hh

/-- Graph node RIB-C3R, lapse groups (c),(d),(e) (RI-GAPS-B L196–216):
the actual source lapse cancellation terms have the third-radius weight,
using B20a and its crude form under H/U-star/P1. -/
theorem ribC3r_lapseGroups_source5 {Λ c K C uIn : ℝ}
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
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, |ribC3rLapse D Ω r c p| ≤
      (4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2)*
        (|p.1|/|p.2|)^(c^2)*(|p.1|/|p.2|)^2 := by
  intro CG A B T L J CF CN CA CL Q19 Q20 D
  have hC0 : 0 ≤ C := by linarith only [hC]
  obtain ⟨hL,hJ,hQ19,hQ20⟩ := ribC3r_lapseCoefficients_nonneg_cx279n (Λ := Λ) hC0
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have R := c2phiL_radius_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have B20 := ribLapse2_B20a_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have Crude := ribLapse2_crudeLapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have O := c2phiL_lapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  intro p hpD
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hpD.2.1,abs_of_neg hv]; linarith only [hpD.2.2.1]
  have hg := (E p hpD).1
  have hr0 : 0 ≤ r p := by linarith only [hg.2.2.2.2.1,hpD.2.2.1]
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hg.2.2.2.2.2.1,hv,hpD.2.1]
  exact ribC3r_lapseGroups_sourcePoint_cx279n hs.2.1 hpD hlog hlogG
    hU hV hVU hr0 hRU hC0 hL hJ hQ19 hQ20
    (hp p hpD) (R p hpD).2 (O p hpD).1 (Crude p hpD).1 (B20 p hpD).2

end CriticalCollapse.Ria279
