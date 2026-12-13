module

public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2, coefficient enlargement (RI-GAPS-B L162–182):
one nonnegative coefficient dominates the four preceding lapse coefficients. -/
theorem ribLapse2_coefficientOrder (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    a ≤ 1+5*a+b+d ∧ 4*a ≤ 1+5*a+b+d ∧
    b ≤ 1+5*a+b+d ∧ d ≤ 1+5*a+b+d := by
  constructor
  · nlinarith only [ha,hb,hd]
  constructor
  · nlinarith only [ha,hb,hd]
  constructor
  · nlinarith only [ha,hb,hd]
  · nlinarith only [ha,hb,hd]

/-- Graph node RIB-LAPSE2 (RI-GAPS-B L72–99,L162–182):
B19, the exact centre identity, B20a and both crude second-lapse bounds,
with a common uniform coefficient under H/U-star/P1. -/
theorem ribLapse2_source {Λ c K C uIn : ℝ}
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
    let Qr := 1+5*Q19+Q20+QΩ
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤ Qr*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      (p.1 = p.2 → partialV D (partialV D (fun q => Real.log (Ω q))) p =
        |Λ|/2+partialV D (partialV D (fun q => Real.log (lapse c q))) p) ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p-
        partialV D (partialV D (fun q => Real.log (lapse c q))) p+Λ/2| ≤ Qr*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ Qr/|p.2|^2 ∧
      |partialV D (partialV D Ω) p| ≤ Qr*|p.1|^(c^2)*|p.2|^(-c^2-2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 QΩ Qr D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCA : 0 ≤ CA := by dsimp [CA]; positivity
  have hCL : 0 ≤ CL := by dsimp [CL]; positivity
  have hQ19 : 0 ≤ Q19 := by dsimp [Q19]; positivity
  have hQ20 : 0 ≤ Q20 := by change 0 ≤ 1+|Λ|/2+4*Q19; nlinarith only [hQ19,abs_nonneg Λ]
  have hQΩ : 0 ≤ QΩ := by
    change 0 ≤ C*(Q20+(1+L)^2)
    exact mul_nonneg hC0 (add_nonneg hQ20 (sq_nonneg _))
  have hcOrder := ribLapse2_coefficientOrder Q19 Q20 QΩ hQ19 hQ20 hQΩ
  have h19 : Q19 ≤ Qr := hcOrder.1
  have h20 : 4*Q19 ≤ Qr := hcOrder.2.1
  have hlogQ : Q20 ≤ Qr := hcOrder.2.2.1
  have hOQ : QΩ ≤ Qr := hcOrder.2.2.2
  have H19 := ribLapse2_B19_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have H20 := ribLapse2_B20a_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have HC := ribLapse2_crudeLapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have Z := ribLapse2_centre_source hK hC huIn hP1 hs hΓ hrr
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  intro p hpD
  have he := ribLapse2_second_sub hs.2.1 hlog hlogG hpD
  change partialV D (partialV D (logLapseError Ω c)) p = _ at he
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := H19 p hpD
    change |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤ Q19*|p.1|^(c^2)*|p.2|^(-c^2-1) at hh
    have hm := mul_le_mul_of_nonneg_right h19 (show 0 ≤ |p.1|^(c^2)*|p.2|^(-c^2-1) by positivity)
    have hh' : |partialV D (partialU D (partialV D (logLapseError Ω c))) p| ≤
        Q19*(|p.1|^(c^2)*|p.2|^(-c^2-1)) := by simpa only [mul_assoc] using hh
    simpa only [mul_assoc] using hh'.trans hm
  · intro hdg
    have eq : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    have hz := Z p.1 (eq ▸ hpD)
    rw [← eq,he] at hz
    rw [abs_of_neg hΛ]
    linarith only [hz]
  · have hh := (H20 p hpD).2
    change |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤ 4*Q19*(|p.1|/|p.2|)^(c^2+1) at hh
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right h20 (by positivity))
  · have hh := (HC p hpD).1
    exact hh.trans (div_le_div_of_nonneg_right hlogQ (sq_nonneg _))
  · have hh := (HC p hpD).2
    change |partialV D (partialV D Ω) p| ≤ QΩ*|p.1|^(c^2)*|p.2|^(-c^2-2) at hh
    have hm := mul_le_mul_of_nonneg_right hOQ (show 0 ≤ |p.1|^(c^2)*|p.2|^(-c^2-2) by positivity)
    have hh' : |partialV D (partialV D Ω) p| ≤
        QΩ*(|p.1|^(c^2)*|p.2|^(-c^2-2)) := by simpa only [mul_assoc] using hh
    simpa only [mul_assoc] using hh'.trans hm

end CriticalCollapse.Ria279
