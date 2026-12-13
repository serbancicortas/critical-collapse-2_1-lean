module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundCEps

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Model2 DoubleNull Ri211 NCData

/-- Graph node BG-CEPS: all B1–B5 background
bounds on the actual epsilon curve, with one constant before the cone and
epsilon. Every quantitative estimate and actual curve comparison is proved.
The named BG-STRIP premise retains all three field identities. -/
theorem bgCeps_of_inputs (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ)
    (hΛ : Λ < 0) (hc : c^2=1-1/(2*(n:ℝ))) :
    ∃ epsBG > 0, epsBG ≤ 1/20 ∧ ∃ U0 > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U0) 0,
      let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
      let D := regionK (c^2) (K/4) uIn
      ∀ ΩI rI φI Ωbg rbg φbg : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D ΩI rI φI →
      HasCenterData D (phiCenterLog c) ΩI rI φI →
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
  have hc0 : 7/8 ≤ c^2 := by rw [hc]; linarith only [hdiv]
  have hc1 : c^2 < 1 := by
    rw [hc]
    have : 0 < 1/(2*(n:ℝ)) := by positivity
    linarith only [this]
  obtain ⟨e1,he1,he120,U1,hU1,C,hC,H⟩ := bgCeps_solution c Λ hΛ hc0 hc1
  obtain ⟨e2,he2,_,U2,hU2,_,HG⟩ := bgCeps_actualCurve_location c Λ hc0 hc1 hΛ
  refine ⟨min e1 e2,lt_min he1 he2,(min_le_left _ _).trans he120,
    min U1 U2,lt_min hU1 hU2,C,hC,?_⟩
  intro uIn huIn K D ΩI rI φI Ωbg rbg φbg hs hdata hBGStrip eps heps u huu p g a
  have hu1 : uIn ∈ Ico (-U1) 0 := by
    refine ⟨?_,huIn.2⟩
    have := min_le_left U1 U2
    linarith only [huIn.1,this]
  have hu2 : uIn ∈ Ico (-U2) 0 := by
    refine ⟨?_,huIn.2⟩
    have := min_le_right U1 U2
    linarith only [huIn.1,this]
  have he1' : eps ∈ Ioc (0:ℝ) e1 := ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  have he2' : eps ∈ Ioc (0:ℝ) e2 := ⟨heps.1,heps.2.trans (min_le_right _ _)⟩
  have hp : p ∈ D := (HG uIn hu2 eps he2' u huu).2.2.1
  have hf := H uIn hu1 ΩI rI φI hs hdata eps he1' u huu
  have hr := hBGStrip.2.1 hp
  have hrv := partialV_congr hBGStrip.2.1 hp
  have hru := partialU_congr hBGStrip.2.1 hp
  have hphiv := partialV_congr hBGStrip.2.2 hp
  have hg : renormLapse D ΩI rI p=renormLapse D Ωbg rbg p := by
    dsimp only [renormLapse]
    rw [hBGStrip.1 hp,hrv]
  have hlog : EqOn (fun q => Real.log (renormLapse D ΩI rI q))
      (fun q => Real.log (renormLapse D Ωbg rbg q)) D := by
    intro q hq
    dsimp only [renormLapse]
    rw [hBGStrip.1 hq,partialV_congr hBGStrip.2.1 hq]
  have hdlog := partialV_congr hlog hp
  dsimp only at hf
  dsimp only [D,K,p] at hdlog hg hrv hru hphiv hr
  dsimp only [g,a,p]
  simpa only [hdlog,hg,hrv,hru,hphiv,hr] using hf

end CriticalCollapse.MiscBGA
