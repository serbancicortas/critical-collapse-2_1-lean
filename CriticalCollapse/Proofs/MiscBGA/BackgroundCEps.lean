module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundCurve
public import CriticalCollapse.Proofs.MiscBGA.BackgroundGarfLog
public import CriticalCollapse.Proofs.MiscBGA.BackgroundPointwise

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Model2 DoubleNull Ri211 Riabc272 NCData GarfExact

/-- Graph node BG-CEPS, for the actual
centre-normalized wider-strip solution. All five source clauses are stated
directly and share one constant selected before uIn, epsilon and all fields.
Both actual epsilon-curve location and the precise B2 exponent are proved.
Identification with the glued background is a separate BG-STRIP input. -/
theorem bgCeps_solution (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 7/8 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ epsBG > 0, epsBG ≤ 1/20 ∧ ∃ U0 > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U0) 0,
      let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
      let D := regionK (c^2) (K/4) uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω r φ →
      HasCenterData D (phiCenterLog c) Ω r φ →
      ∀ eps ∈ Ioc (0:ℝ) epsBG, ∀ u ∈ Icc uIn (Elem.uEps eps),
      let p := (u,vCurveEps c Λ eps u)
      let g := renormLapse D Ω r p
      let a := c^2*(c^2+1)
      |partialV D (fun q => Real.log (renormLapse D Ω r q)) p-(c^2/|p.2|)| ≤ C*|u|^(2-a)/|p.2| ∧
      C⁻¹*|u|^(-c^2*((cEps c eps)^2+1)) ≤ g ∧
      g ≤ C*|u|^(-c^2*((cEps c eps)^2+1)) ∧
      |Real.log g-(Real.log 2-2*c^2*Real.log (4*Real.sqrt (|p.2|/|u|)))| ≤ C*|u|^(2-a) ∧
      |partialV D r p-1/2| ≤ C*|u|^(2-a) ∧ partialV D r p ∈ Icc (1/4) (3/4) ∧
      |r p-|u|/2| ≤ C*(|u|^3+|u|^(c^2+2)) ∧
      |partialU D r p+1/2| ≤ C*|u|^2 ∧
      |partialV D φ p-c/(Real.sqrt (|u| *|p.2|)+|p.2|)| ≤ C*|u|^(1-a) ∧
      ∃ e : ℝ, partialV D φ p=(c/(Real.sqrt (|u| *|p.2|)+|p.2|))*(1+e) ∧
        |e| ≤ C*|u|^(2-a) := by
  let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
  have hLp : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  have hK4 : 0 < K/4 := by positivity
  have hc0 : 3/4 ≤ c^2 := by linarith only [hc]
  have hcnz : c ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
  obtain ⟨e,he,he20,UG,hUG,hUG1,HG⟩ := bgCeps_actualCurve_location c Λ hc hc1 hΛ
  obtain ⟨UP,hUP,hUP1,CP,hCP,HP⟩ := bgCeps_solution_pointwise c Λ (K/4) (8*K)
    hΛ hc0 hc1 hK4 (by positivity)
  obtain ⟨UB,hUB,CB,hCB,HB⟩ := bgCepsB1p_solution c Λ (K/4) hΛ hc0 hc1 hK4
  let S := Real.sqrt (8*K)
  let E := CP+4*S
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨CG,hCG,HC⟩ := bgCeps_uniformLapsePower (sq_nonneg c)
    (show 0 < K/2 by positivity) (show K/2 ≤ 2*K by linarith) hE
  let C := CP+CB+2*S+E+CG+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hPC : CP ≤ C := by dsimp [C]; linarith only [hCP,hCB,hS,hE,hCG]
  have hBC : CB+2*S ≤ C := by dsimp [C]; linarith only [hCP,hCB,hS,hE,hCG]
  have hEC : E ≤ C := by dsimp [C]; linarith only [hCP,hCB,hS,hE,hCG]
  have hGC : CG ≤ C := by dsimp [C]; linarith only [hCP,hCB,hS,hE,hCG]
  let U0 := min UG (min UP UB)
  have hU0 : 0 < U0 := lt_min hUG (lt_min hUP hUB)
  refine ⟨e,he,he20,U0,hU0,C,hC,?_⟩
  intro uIn huIn K' D Ω r φ hs hdata eps heps u huu p g a
  have huG : uIn ∈ Ico (-UG) 0 := by
    refine ⟨?_,huIn.2⟩
    have := min_le_left UG (min UP UB)
    linarith only [huIn.1,this]
  have huP : uIn ∈ Ico (-UP) 0 := by
    refine ⟨?_,huIn.2⟩
    have := (min_le_right UG (min UP UB)).trans (min_le_left UP UB)
    linarith only [huIn.1,this]
  have huB : uIn ∈ Ico (-UB) 0 := by
    refine ⟨?_,huIn.2⟩
    have := (min_le_right UG (min UP UB)).trans (min_le_right UP UB)
    linarith only [huIn.1,this]
  obtain ⟨hKl,hKh,hp,hcap,hsmall⟩ := HG uIn huG eps heps u huu
  change p ∈ D at hp
  change |p.2| ≤ 8*K*|p.1|^(c^2+2) at hcap
  change Real.sqrt (|p.2|/|u|) ≤ S*|u|^(2-a) at hsmall
  change K/2 ≤ curveCoeffEps c Λ eps at hKl
  change curveCoeffEps c Λ eps ≤ 2*K at hKh
  obtain ⟨hgp,hlog,hrv,hrvI,hr,hru,hphi,hrelative⟩ := HP uIn huP Ω r φ hs hdata p hp hcap
  have hp0 : p ∈ D0 := Rij276.regionK_subset_D0 hK4 hp
  have hu : u < 0 := huu.2.trans_lt (Elem.uEps_neg heps.1)
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hU1 : |u| ≤ 1 := by
    rw [abs_of_neg hu]
    linarith only [huu.1,huG.1,hUG1]
  have hv : 0 < |p.2| := abs_pos.mpr hp0.2.ne
  have hpower : |u|^(2-a) ≤ 1 := Real.rpow_le_one hU.le hU1 (by
    dsimp [a]
    nlinarith only [mul_nonneg (show 0 ≤ 1-c^2 by linarith only [hc1])
      (show 0 ≤ c^2+2 by positivity)])
  obtain ⟨er,her,hebound⟩ := HB uIn huB Ω r φ hs hdata p hp
  have hB1 := bgCeps_B1_of_relative (sq_nonneg c) hc1.le hv (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hU.le _) hCB.le hS hebound hsmall her
  have hlogG := bgCeps_garfinkleLog c hp0
  change Real.log (gamma c p)=_ at hlogG
  rw [hlogG] at hlog
  have hprec := bgCeps_logExpansion (sq_nonneg c) hc1.le (Real.sqrt_nonneg _) hsmall hlog
  change |Real.log g-(Real.log 2-2*c^2*Real.log (4*Real.sqrt (|p.2|/|u|)))| ≤ E*|u|^(2-a) at hprec
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by
    have he20' := heps.2.trans he20
    linarith only [he20']) hcnz
  have hratio : alphaEps c eps/(cEps c eps)^2=(cEps c eps)^2+1 := by
    unfold alphaEps
    field_simp
  have hcurve : |p.2|=curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2) := by
    change |vCurveEps c Λ eps u|=_
    rw [abs_of_neg hp0.2]
    change -vCurveEps c Λ eps u=_
    dsimp only [vCurveEps,curveCoeffEps]
    rw [hratio,show 1+((cEps c eps)^2+1)=(cEps c eps)^2+2 by ring]
    ring
  have hcoeffp : 0 < curveCoeffEps c Λ eps := (by positivity : 0 < K/2).trans_le hKl
  have hlead := bgCeps_leadingLog (d := c^2) hU hcoeffp hcurve
  have hlogbound : |Real.log g-Real.log
      ((2*4^(-2*c^2)*(curveCoeffEps c Λ eps)^(-c^2))*|u|^(-c^2*((cEps c eps)^2+1)))| ≤ E := by
    rw [hlead]
    exact hprec.trans (by nlinarith only [mul_le_mul_of_nonneg_left hpower hE])
  have hg := HC |u| ((cEps c eps)^2) (curveCoeffEps c Λ eps) g hU hKl hKh hgp hlogbound
  have hinv : C⁻¹ ≤ CG⁻¹ := (inv_le_inv₀ hC hCG).mpr hGC
  refine ⟨hB1.trans (by gcongr),
    (mul_le_mul_of_nonneg_right hinv (by positivity)).trans hg.1,
    hg.2.trans (by gcongr),hprec.trans (by gcongr),
    hrv.trans (by gcongr),hrvI,hr.trans (by gcongr),
    hru.trans (by gcongr),hphi.trans (by gcongr),?_⟩
  obtain ⟨er,her,heb⟩ := hrelative
  exact ⟨er,her,heb.trans (by gcongr)⟩

end CriticalCollapse.MiscBGA
