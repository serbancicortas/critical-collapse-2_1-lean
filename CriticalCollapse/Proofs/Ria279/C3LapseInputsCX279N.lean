module

public import CriticalCollapse.Proofs.Ria279.C3LapseTransfer

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3R, the nonnegative coefficients of the lapse terms
(RI-GAPS-B L205–216), with the preceding source constants unchanged. -/
theorem ribC3r_lapseCoefficients_nonneg_cx279n {Λ C : ℝ} (hC : 0 ≤ C) :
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
    0 ≤ L ∧ 0 ≤ J ∧ 0 ≤ Q19 ∧ 0 ≤ Q20 := by
  intro CG A B T L J CF CN CA CL Q19 Q20
  have hCG : 0 ≤ CG := by dsimp only [CG]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hCF : 0 ≤ CF := by dsimp only [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp only [CN]; positivity
  have hCA : 0 ≤ CA := by dsimp only [CA]; positivity
  have hCL : 0 ≤ CL := by dsimp only [CL]; positivity
  have hQ19 : 0 ≤ Q19 := by dsimp only [Q19]; positivity
  have hQ20 : 0 ≤ Q20 := by dsimp only [Q20]; positivity
  exact ⟨hL,hJ,hQ19,hQ20⟩

/-- Graph node RIB-C3R, conversion of the source B20a and radius inputs
to the pointwise lapse estimate (RI-GAPS-B L205–216). -/
theorem ribC3r_lapseGroups_sourcePoint_cx279n
    {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ} {Λ c C J L Q19 Q20 : ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffOn ℝ D) (hpD : p ∈ D)
    (hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D)
    (hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D)
    (hU : 0 < |p.1|) (hV : 0 < |p.2|) (hVU : |p.2| ≤ |p.1|)
    (hr0 : 0 ≤ r p) (hRU : r p ≤ |p.1|)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hQ19 : 0 ≤ Q19) (hQ20 : 0 ≤ Q20)
    (hp : |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hrvv : |partialV D (partialV D r) p| ≤
      4*J*r p*(|p.1|/|p.2|)^(c^2+1))
    (hl : |partialV D (fun q => Real.log (Ω q)) p| ≤ (1+L)/|p.2|)
    (hlv : |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ Q20/|p.2|^2)
    (herr : |partialV D (partialV D (logLapseError Ω c)) p+Λ/2| ≤
      4*Q19*(|p.1|/|p.2|)^(c^2+1)) :
    |ribC3rLapse D Ω r c p| ≤
      (4*J*(1+L)+C*Q20+(|Λ|/2+4*Q19)/2)*
        (|p.1|/|p.2|)^(c^2)*(|p.1|/|p.2|)^2 := by
  let X := (|p.1|/|p.2|)^(c^2)
  have hX : 1 ≤ X := Real.one_le_rpow ((one_le_div hV).2 hVU) (sq_nonneg c)
  have heX : (|p.1|/|p.2|)^(c^2+1) = X*|p.1|/|p.2| := by
    dsimp only [X]
    rw [Real.rpow_add_one (div_pos hU hV).ne']; ring
  have hrvv' := hrvv
  rw [heX] at hrvv'
  have herr' := herr
  have he := ribLapse2_second_sub hD hlog hlogG hpD
  change partialV D (partialV D (logLapseError Ω c)) p = _ at he
  rw [he,heX] at herr'
  have h4J : 0 ≤ 4*J := mul_nonneg (by norm_num) hJ
  have h1L : 0 ≤ 1+L := by positivity
  have h4Q : 0 ≤ 4*Q19 := mul_nonneg (by norm_num) hQ19
  have hrvv'' : |partialV D (partialV D r) p| ≤ 4*J*r p*X*|p.1|/|p.2| := by
    convert hrvv' using 1; ring
  have herr'' : |partialV D (partialV D (fun q => Real.log (Ω q))) p-
      partialV D (partialV D (fun q => Real.log (lapse c q))) p+Λ/2| ≤
      4*Q19*X*|p.1|/|p.2| := by
    convert herr' using 1; ring
  exact ribC3r_lapseGroups_transfer hr0 hV hVU hRU hX hC h4J h1L hQ20 h4Q
    hp hrvv'' hl hlv herr''

end CriticalCollapse.Ria279
