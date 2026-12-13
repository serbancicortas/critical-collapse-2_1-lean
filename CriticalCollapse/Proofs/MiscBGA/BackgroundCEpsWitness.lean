module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundCEpsSource
public import CriticalCollapse.Proofs.Ria279.UniformRootSeven

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Model2 DoubleNull Ri211 Riabc272 NCData

/-- Graph node BG-CEPS: the landed RR-63A-U
constructs the wider z-1 source witness. All B1–B5 clauses hold for any
background identified with it by the complete three-field BG-STRIP input.
No qualitative source solution or quantitative estimate is assumed. All
constants precede uIn, epsilon and both triples of fields. -/
theorem bgCeps_background_of_inputs (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ)
    (hΛ : Λ < 0) (hc : c^2=1-1/(2*(n:ℝ))) :
    ∃ epsBG > 0, epsBG ≤ 1/20 ∧ ∃ U0 > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U0) 0,
      let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
      let D := regionK (c^2) (K/4) uIn
      ∃ ΩI rI φI : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D ΩI rI φI) ∧
      HasCenterData D (phiCenterLog c) ΩI rI φI ∧
      ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      ∀ (hBGStrip : EqOn ΩI Ωbg D ∧ EqOn rI rbg D ∧ EqOn φI φbg D),
      ∀ eps ∈ Ioc (0:ℝ) epsBG, ∀ u ∈ Icc uIn (Elem.uEps eps),
      let p := (u,vCurveEps c Λ eps u)
      let g := renormLapse D Ωbg rbg p
      let a := c^2*(c^2+1)
      |partialV D (fun q => Real.log (renormLapse D Ωbg rbg q)) p-(c^2/|p.2|)| ≤ C*|u|^(2-a)/|p.2| ∧
      C⁻¹*|u|^(-c^2*((cEps c eps)^2+1)) ≤ g ∧
      g ≤ C*|u|^(-c^2*((cEps c eps)^2+1)) ∧
      |Real.log g-(Real.log 2-2*c^2*Real.log (4*Real.sqrt (|p.2|/|u|)))| ≤ C*|u|^(2-a) ∧
      |partialV D rbg p-1/2| ≤ C*|u|^(2-a) ∧ partialV D rbg p ∈ Icc (1/4) (3/4) ∧
      |rbg p-|u|/2| ≤ C*(|u|^3+|u|^(c^2+2)) ∧
      |partialU D rbg p+1/2| ≤ C*|u|^2 ∧
      |partialV D φbg p-c/(Real.sqrt (|u| *|p.2|)+|p.2|)| ≤ C*|u|^(1-a) ∧
      ∃ e : ℝ, partialV D φbg p=(c/(Real.sqrt (|u| *|p.2|)+|p.2|))*(1+e) ∧
        |e| ≤ C*|u|^(2-a) := by
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n:ℝ) := by linarith only [hnR]
  have hdiv : 1/(2*(n:ℝ)) ≤ (1/8:ℝ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hnR]
  have hc0 : 3/4 ≤ c^2 := by rw [hc]; linarith only [hdiv]
  have hcp : 0 < c^2 := by linarith only [hc0]
  have hz : zC c-1 ∈ Icc (-4:ℝ) (-2) := by
    have hi : 1/(2*c^2) ≤ (1:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hc0]
    have hp : 0 ≤ 1/(2*c^2) := by positivity
    dsimp only [zC]
    constructor <;> linarith only [hi,hp]
  let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
  have hKdef : (4:ℝ)^(zC c-1)*|Λ|^(1/c^2)=K/4 := by
    rw [Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0)]
    dsimp only [K]
    ring
  have hparam : (c^2,K/4) ∈ campaignParameters n Λ := by
    refine ⟨(c^2,zC c-1),⟨⟨hc0,hc.le⟩,hz⟩,?_⟩
    exact Prod.ext rfl hKdef
  obtain ⟨_,_,_,_,UR,hUR,_,HR⟩ := Ria279.rr63aU hn hΛ
  obtain ⟨e,he,he20,UB,hUB,C,hC,HB⟩ := bgCeps_of_inputs n hn c Λ hΛ hc
  refine ⟨e,he,he20,min UR UB,lt_min hUR hUB,C,hC,?_⟩
  intro uIn huIn K' D
  have hR : |uIn| ≤ UR := by
    rw [abs_of_neg huIn.2]
    have := min_le_left UR UB
    linarith only [huIn.1,this]
  have hB : uIn ∈ Ico (-UB) 0 := by
    refine ⟨?_,huIn.2⟩
    have := min_le_right UR UB
    linarith only [huIn.1,this]
  obtain ⟨ΩI,rI,φI,hsol,hdata,_⟩ := HR c (K/4) uIn hparam huIn.2 hR
  refine ⟨ΩI,rI,φI,hsol,hdata,?_⟩
  intro Ωbg rbg φbg hBGStrip
  exact HB uIn hB ΩI rI φI Ωbg rbg φbg (hsol 2 le_rfl) hdata hBGStrip

end CriticalCollapse.MiscBGA
