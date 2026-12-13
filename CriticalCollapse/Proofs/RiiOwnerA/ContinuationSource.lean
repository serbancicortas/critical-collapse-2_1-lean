module

public import CriticalCollapse.Proofs.RiiOwnerA.GlobalFinalBounds
public import CriticalCollapse.Proofs.RiiOwnerA.SmoothSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riabc272 Riixi300 Riia291

/-- Graph node RII-BC (RII-MAIN-GAPS §6.1–6.4): the unique actual
centre-data continuation exists globally and satisfies all final Region II
bounds at one threshold depending only on n and Lambda. The curve-data
constant A is chosen from the landed source data before U and C; every
standing-A consumer is instantiated at this same datum. Qualitative collar
constants do not enter the threshold. Every source conclusion is direct. -/
theorem riiBc (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) → ∀ uIn ∈ Ico (-U) 0,
      let RI := regionI c Λ uIn
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      D = RI ∪ regionII c Λ uIn ∧
      ∃ Ω r φ : ℝ × ℝ → ℝ,
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      IsDoubleNullSolution 2 Λ D Ω r φ ∧ HasCenterData D (phiCenterLog c) Ω r φ ∧
      IsDoubleNullSolution 2 Λ RI Ω r φ ∧ HasCenterData RI (phiCenterLog c) Ω r φ ∧
      HasCurveCData c Λ uIn RI A Ω r φ ∧
      (∀ p ∈ D, (p.2-p.1)/4 ≤ r p) ∧
      (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ D Ω' r' φ' → HasCenterData D (phiCenterLog c) Ω' r' φ' →
        EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D) ∧
      ∀ p ∈ regionII c Λ uIn,
        let W := (|p.2|^(c^2)*|p.1|^(-c^2)+|p.1|^(2:ℕ))⁻¹
        let T := 1+|p.1|^(c^2+2)*|p.2|^(-c^2)
        let P := |p.1|^(c^2)*|p.2|^(-c^2)
        let γ := Ω p / partialV D r p
        let I := ∫ v in vCurve c Λ p.1..p.2, Ω (p.1,v)*r (p.1,v)
        let R := regionIIRect n c Λ uIn p.1 (coordV n p.2)
        let E1 := (∫ V in coordV n (vCurve c Λ p.1)..coordV n p.2, partialV R ψ (p.1,V)^2) +
          regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1|⁻¹ * partialV R ψ q^2)
        let E2 := ∫ u in p.1..uCurve c Λ p.2, |u|^(c^2)*partialU R ψ (u,coordV n p.2)^2
        (C⁻¹*W ≤ γ ∧ γ ≤ C*W) ∧
        (C⁻¹*T ≤ partialV D r p ∧ partialV D r p ≤ C*T) ∧
        (Ω p = γ*partialV D r p ∧ C⁻¹*P ≤ Ω p ∧ Ω p ≤ C*P) ∧
        |r p+p.1/2| ≤ C*|p.1|^(c^2+2) ∧
        |partialU D r p+1/2| ≤ A*|p.1|^(2:ℕ)+|Λ|/2*I ∧
        A*|p.1|^(2:ℕ)+|Λ|/2*I ≤ C*|p.1|^(2:ℕ) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧
          γ = ((4:ℝ)^(2*c^2-1/2)*|p.2|^(c^2)*|p.1|^(-c^2) +
            |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ))⁻¹*(1+e)) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧ γ = gammaA c Λ p*(1+e)) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧ partialV D r p = dvRA c Λ p*(1+e)) ∧
        E1 ≤ (1/2)*|p.1|^(delta1 n) ∧
        (∀ V ∈ Icc (coordV n (vCurve c Λ p.1)) (coordV n p.2),
          (∫ u in p.1..uCurve c Λ (-|V|^(2*n)), |u|^(c^2)*partialU R ψ (u,V)^2) ≤
            (1/2)*|p.1|^(delta2 n)) ∧
        |γ-gammaA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*W ∧
        |partialV D r p-dvRA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*T ∧
        E1 ≤ C*|p.1|^(2+(4*(n:ℝ)-1)/(4*(n:ℝ)^2)) ∧
        E2 ≤ C*|p.1|^((5*(n:ℝ)-1)/(2*(n:ℝ)^2)) := by
  obtain ⟨UI,hUI,A,hA,HRI⟩ := Rii295.bootstrapSetupAndInitialII n hn Λ hΛ
  obtain ⟨UG,hUG,HG⟩ := riiBc_global_from_regionI n hn Λ hΛ A hA
  obtain ⟨UQ,hUQ,HQ⟩ := riiBc_global_bootstrap n hn Λ hΛ A hA
  obtain ⟨UF,hUF,C,hC,HF⟩ := riiBc_global_final_bounds n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2*n)
  let K : ℝ := (4 : ℝ) ^ (-2-1/(2*q)) * |Λ| ^ (1/q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3/4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hK : 0 < K := by dsimp [K]; have hL := abs_pos.mpr hΛ.ne; positivity
  let U₀ := bootstrapThreshold Λ q K
  have hU₀ : 0 < U₀ := riaBc_threshold_positive hΛ hqlo hqhi hK
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UI,UG,UQ,UF,U₀] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨A,hA,U,hU,C,hC,?_⟩
  intro c hc uIn huIn RI D
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,HU UI (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huQ : uIn ∈ Ico (-UQ) 0 := ⟨by linarith [huIn.1,HU UQ (by simp)],huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1,HU UF (by simp)],huIn.2⟩
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hKc : Riid288.curveK c Λ = K := by unfold Riid288.curveK zC K; rw [hc]
  have huBase : uIn ∈ Ico (-bootstrapThreshold Λ (c^2) (Riid288.curveK c Λ)) 0 := by
    refine ⟨?_,huIn.2⟩
    rw [hKc,hc]
    linarith [huIn.1,HU U₀ (by simp)]
  have hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u := by
    intro u hu
    have H := Riid288.curveC_mem_regionI hΛ hcB.1 hcB.2.1 huBase
      ((Riid288.mem_curveC_iff_vCurve (p := (u,vCurve c Λ u))).mpr ⟨hu,rfl⟩)
    exact H.2.2.2.2.1
  have hCcurve : curveC c Λ uIn ⊆ RI := fun p hp =>
    (Riid288.curveC_mem_regionI hΛ hcB.1 hcB.2.1 huBase hp).2.2.2.2.2.2.1
  have hDom : D = regionI c Λ uIn ∪ regionII c Λ uIn := by
    ext p
    constructor
    · intro hp
      rcases le_total p.2 (vCurve c Λ p.1) with hv | hv
      · exact Or.inl ⟨hp.1,hp.2.1.trans_lt hp.2.2,hp.2.1,hv⟩
      · exact Or.inr ⟨hp.1,hp.2.1.trans_lt hp.2.2,hv,hp.2.2⟩
    · rintro (hp | hp)
      · exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
      · exact ⟨hp.1,(hcurve p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  refine ⟨hDom,?_⟩
  obtain ⟨ΩI,rI,φI,hSolI,hDataI,hCurveI,_⟩ := HRI c hc uIn huI
  have hRI := hSolI 2 (by norm_num)
  obtain ⟨Ω,r,φ,hSol,heI,hrad,hcentre,hunique⟩ :=
    HG c hc uIn huG ΩI rI φI hRI hDataI hCurveI hcurve
  have hRID : RI ⊆ D := fun p hp => ⟨hp.1,hp.2.2.1,
    hp.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
  have hData : HasCenterData D (phiCenterLog c) Ω r φ :=
    riiBc_centerData_of_regionI hSol hRI hDataI hRID heI.1 heI.2.1 heI.2.2 hcurve
      (fun p hu huv hv => hrad p ⟨hu,huv,hv⟩)
  have hRIg : IsDoubleNullSolution 2 Λ RI Ω r φ :=
    Model2.isDoubleNullSolution_mono hSol hRID hRI.2.1
  have hCentreRIg := riiBc_centerData_congr heI.1 heI.2.1 heI.2.2 hDataI
  have hCurveRIg := riiBc_curveData_congr hCcurve heI.1 heI.2.1 heI.2.2 hCurveI
  have hQ := HQ c hc uIn huQ Ω r φ hRIg hCentreRIg hCurveRIg hSol hData hcurve
  have hFinal := HF c hc uIn huF Ω r φ hRIg hCurveRIg hSol hcurve
    (fun i p hp => hQ p hp i)
  refine ⟨Ω,r,φ,hSol,hData,hRIg,hCentreRIg,hCurveRIg,hrad,?_,hFinal⟩
  intro Ω' r' φ' hSol' hData'
  apply hunique Ω' r' φ' hSol'
  · intro p hp hlt
    have H := hData'.1 p hp
    exact lt_of_le_of_ne H.1 (fun hz => hlt.ne (H.2.mp hz.symm))
  · intro t htu ht0
    have ht : (t,t) ∈ D := ⟨htu,le_rfl,ht0⟩
    have H := hData'.2 (t,t) ht rfl
    exact ⟨(hData'.1 (t,t) ht).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩

end CriticalCollapse.RiiOwnerA
