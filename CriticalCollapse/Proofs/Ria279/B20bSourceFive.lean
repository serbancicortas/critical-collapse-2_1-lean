module

public import CriticalCollapse.Proofs.Ria279.LapseCrudeSource
public import CriticalCollapse.Proofs.Ria279.LapseB20bAlgebra
public import CriticalCollapse.Proofs.Ria279.B20bInputsFive
public import CriticalCollapse.Proofs.Ria279.B20bTransfer

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2B, coefficient enlargement (RI-GAPS-B L183–189). -/
theorem ribLapse2B_lapseCoefficient5 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ a+4*a*b :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) ha) hb)

/-- Graph node RIB-LAPSE2B, nonnegative B20a multiplier (RI-GAPS-B L183–189). -/
theorem ribLapse2B_four_nonneg5 (a : ℝ) (ha : 0 ≤ a) : 0 ≤ 4*a :=
  mul_nonneg (by norm_num) ha

/-- Graph node RIB-LAPSE2B, nonnegative crude lapse multiplier
(RI-GAPS-B L183–189). -/
theorem ribLapse2B_one_add_nonneg5 (a : ℝ) (ha : 0 ≤ a) : 0 ≤ 1+a :=
  add_nonneg (by norm_num) ha

/-- Graph node RIB-LAPSE2B, exact subtraction of second lapse formulas
(RI-GAPS-B L183–189). -/
theorem ribLapse2B_secondSubtract5 (a b L LG Lv LGv : ℝ) :
    a*(Lv+L^2)-b*(LGv+LG^2) =
      (a-b)*(Lv+L^2)+b*((Lv-LGv)+(L-LG)*(L+LG)) := by ring

/-- Graph node RIB-LAPSE2B, the exact second-derivative lapse difference
(RI-GAPS-B L183–189). -/
theorem ribLapse2B_secondFormulaSub5 {a b L LG Lv LGv W WG : ℝ}
    (hW : W = a*(Lv+L^2)) (hWG : WG = b*(LGv+LG^2)) :
    W-WG = (a-b)*(Lv+L^2)+b*((Lv-LGv)+(L-LG)*(L+LG)) := by
  rw [hW,hWG]
  exact ribLapse2B_secondSubtract5 a b L LG Lv LGv

/-- Graph node RIB-LAPSE2B, Garfinkle logarithmic derivative
(RI-GAPS-B L183–189): restrict the source bound to the Region I domain. -/
theorem ribLapse2B_backgroundLog5 {c K uIn : ℝ}
    (hK : 0 < K) (hcabs : |c| ≤ 1)
    (hD : UniqueDiffOn ℝ (regionK (c^2) K uIn))
    {p : ℝ × ℝ} (hp : p ∈ regionK (c^2) K uIn) :
    |partialV (regionK (c^2) K uIn) (fun q => Real.log (lapse c q)) p| ≤ 1/|p.2| := by
  have hD0 : regionK (c^2) K uIn ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hlogG0 : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D0 :=
    hG0.2.2.1.log (fun q hq => (hG0.2.2.2.2.2.1 q hq).ne')
  have egV := Model2.partialV_subset hD0 hD hp
    (hlogG0.differentiableOn (by norm_num) p (hD0 hp))
  rw [egV]
  have hh := (GarfEight.garfEight_sourceBounds c hcabs (hD0 hp)).2.2.2.2.2.2.1
  simpa only [Real.rpow_neg_one,one_div] using hh

/-- Graph node RIB-LAPSE2B, B20b (RI-GAPS-B L183–189):
the actual second outgoing lapse difference has the source ratio weight,
using the proved B15 and B20a predecessors under H/U-star/P1 alone. -/
theorem ribLapse2B_source5 {Λ c K C uIn : ℝ}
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
    let CB := L+4*L*C
    let QB := CB*(Q20+(1+L)^2)+(|Λ|/2+4*Q19)+CB*((1+L)+1)
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, |partialV D (partialV D Ω) p-partialV D (partialV D (lapse c)) p| ≤
      QB*(|p.1|/|p.2|)^(2*c^2+3/2) := by
  intro CG A B T L J CF CN CA CL Q19 Q20 CB QB D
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
  have hCB : 0 ≤ CB := by
    change 0 ≤ L+4*L*C
    nlinarith only [hL,mul_nonneg hL hC0]
  have H15 := ribLapse2B_B15_inputs5 hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have B20 := ribLapse2_B20a_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have Crude := ribLapse2_crudeLapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hunit hs hΓ hp hq hrr hφ3 hΩ
  have O := c2phiL_lapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hD0 hs.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩
  intro p hpD
  have hv := (hD0 hpD).2
  have hU : 0 < |p.1| := abs_pos.mpr hpD.2.1.ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  let x := |p.1|/|p.2|
  have hx : 1 ≤ x := (one_le_div hV).2 (by
    rw [abs_of_neg hv,abs_of_neg hpD.2.1]; linarith only [hpD.2.2.1])
  obtain ⟨hr0,hRU,hΩdiff',hΩG,hLerr'⟩ := H15 p hpD
  have hLG : |partialV D (fun q => Real.log (lapse c q)) p| ≤ 1/|p.2| :=
    ribLapse2B_backgroundLog5 hK hcabs hs.2.1 hpD
  have hErr := (B20 p hpD).2
  change |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤ 4*Q19*x^(c^2+1) at hErr
  have he2 := ribLapse2_second_sub hs.2.1 hlog hlogG hpD
  change partialV D (partialV D (logLapseError Ω c)) p = _ at he2
  rw [he2] at hErr
  have heΩ := ribLapse2_second_formula hs.2.1 hs.2.2.1 (fun q hq => hs.2.2.2.2.2.1 q hq) hpD
  have heG := ribLapse2_second_formula hs.2.1 hG.2.2.1 (fun q hq => hG.2.2.2.2.2.1 q hq) hpD
  have h1L : 0 ≤ 1+L := ribLapse2B_one_add_nonneg5 L hL
  have h4Q : 0 ≤ 4*Q19 := ribLapse2B_four_nonneg5 Q19 hQ19
  have heW := ribLapse2B_secondFormulaSub5 heΩ heG
  have hh := ribLapse2B_pointwise
    (R := r p) (U := |p.1|) (V := |p.2|) (x := x) (d := c^2) (Λ := Λ)
    (CB := CB) (CL := 1+L) (CC := Q20) (CA := 4*Q19)
    (Ω := Ω p) (ΩG := lapse c p)
    (L := partialV D (fun q => Real.log (Ω q)) p)
    (LG := partialV D (fun q => Real.log (lapse c q)) p)
    (Lv := partialV D (partialV D (fun q => Real.log (Ω q))) p)
    (LGv := partialV D (partialV D (fun q => Real.log (lapse c q))) p)
    (W := partialV D (partialV D Ω) p-partialV D (partialV D (lapse c)) p)
    hr0 hV hRU rfl hx (sq_nonneg c) hCB
    h1L hQ20 h4Q
    hΩdiff' hΩG (O p hpD).1 hLG (Crude p hpD).1 hLerr' hErr heW
  exact hh

end CriticalCollapse.Ria279
