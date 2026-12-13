module

public import CriticalCollapse.Proofs.RiiOwnerA.GlobalFinalBounds
public import CriticalCollapse.Proofs.RiiOwnerA.SmoothSource
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull Riabc272 Riixi300 Riia291
open scoped ContDiff

/-- Graph node P:main-proposition-region-ii#bootstrap-closure-II
(arXiv v1 L.1738; RII-MAIN-GAPS §§6.4–6.5): the actual Region I centre-data
solution has a unique smooth global continuation, with every preliminary,
improved and half-bootstrap estimate at one parameter-only cutoff. The
source data constant A is standing and precedes that cutoff. -/
theorem bootstrapClosureII_of_regionIData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ ΩI rI φI : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) ΩI rI φI →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) ΩI rI φI →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A ΩI rI φI →
      let RI := regionI c Λ uIn
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ D Ω r φ ∧ HasCenterData D (phiCenterLog c) Ω r φ ∧
        (EqOn Ω ΩI RI ∧ EqOn r rI RI ∧ EqOn φ φI RI) ∧
        HasCurveCData c Λ uIn RI A Ω r φ ∧
        (ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D) ∧
        (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ D Ω' r' φ' → HasCenterData D (phiCenterLog c) Ω' r' φ' →
          EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D) ∧
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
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
  obtain ⟨UG,hUG,HG⟩ := RiiOwnerA.riiBc_global_from_regionI n hn Λ hΛ A hA
  obtain ⟨UB,hUB,HB⟩ := RiiOwnerA.riiBc_global_bootstrap n hn Λ hΛ A hA
  obtain ⟨UF,hUF,C,hC,HF⟩ := RiiOwnerA.riiBc_global_final_bounds n hn Λ hΛ A hA
  obtain ⟨UC,hUC,HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2*n)
  let K : ℝ := (4 : ℝ) ^ (-2-1/(2*q)) * |Λ| ^ (1/q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3/4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hK : 0 < K := by dsimp [K]; have hL := abs_pos.mpr hΛ.ne; positivity
  let U₀ := bootstrapThreshold Λ q K
  have hU₀ : 0 < U₀ := riaBc_threshold_positive hΛ hqlo hqhi hK
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [UG,UB,UF,UC,U₀] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn ΩI rI φI hRI hDataI hCurveI RI D
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,HU UB (by simp)],huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1,HU UF (by simp)],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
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
  obtain ⟨Ω,r,φ,hSol,heI,hrad,hcentre,hunique⟩ :=
    HG c hc uIn huG ΩI rI φI hRI hDataI hCurveI hcurve
  have hRID : RI ⊆ D := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
  have hRI' : IsDoubleNullSolution 2 Λ RI Ω r φ := Model2.isDoubleNullSolution_mono hSol hRID hRI.2.1
  have hDataRI := RiiOwnerA.riiBc_centerData_congr heI.1 heI.2.1 heI.2.2 hDataI
  have hCurve : HasCurveCData c Λ uIn RI A Ω r φ :=
    RiiOwnerA.riiBc_curveData_congr (fun p hp => (HC c hc uIn huC ΩI rI φI hCurveI p hp).1)
      heI.1 heI.2.1 heI.2.2 hCurveI
  have hData : HasCenterData D (phiCenterLog c) Ω r φ :=
    RiiOwnerA.riiBc_centerData_of_regionI hSol hRI hDataI hRID heI.1 heI.2.1 heI.2.2 hcurve
      (fun p hu huv hv => hrad p ⟨hu,huv,hv⟩)
  have hsm := RiiOwnerA.riiSm_of_global_solution hΛ huIn.2 hSol
    (fun p hu huv hv => by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hrad p ⟨hu,huv,hv⟩) hcentre
  have hhalf := HB c hc uIn huB Ω r φ hRI' hDataRI hCurve hSol hData hcurve
  have hfinal := HF c hc uIn huF Ω r φ hRI' hCurve hSol hcurve (fun i p hp => hhalf p hp i)
  refine ⟨Ω,r,φ,hSol,hData,heI,hCurve,hsm,?_,hfinal⟩
  intro Ω' r' φ' hSol' hData'
  apply hunique Ω' r' φ' hSol'
  · intro p hp hlt
    have H := hData'.1 p hp
    exact lt_of_le_of_ne H.1 (fun hz => hlt.ne (H.2.mp hz.symm))
  · intro t htu ht0
    have ht : (t,t) ∈ D := ⟨htu,le_rfl,ht0⟩
    have H := hData'.2 (t,t) ht rfl
    exact ⟨(hData'.1 (t,t) ht).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩

/-- Graph node P:main-proposition-region-ii#bootstrap-closure-II
(arXiv v1 L.1738; RII-MAIN-GAPS §§6.4–6.5): the actual unique centre-data
solution exists on RI union RII, satisfies every final bootstrap-section
estimate, and is smooth there. The datum A comes from the landed initial
source output before U,C; each standing-A estimate uses that same datum. -/
theorem bootstrapClosureII (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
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
      (ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D) ∧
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
  obtain ⟨A,hA,U,hU,C,hC,HB⟩ := RiiOwnerA.riiBc n hn Λ hΛ
  refine ⟨A,hA,U,hU,C,hC,?_⟩
  intro c hc uIn huIn RI D
  obtain ⟨hD,Ω,r,φ,hSol,hData,hRI,hDataRI,hCurve,hrad,hunique,hbounds⟩ := HB c hc uIn huIn
  have hcentre (t : ℝ) (htu : uIn ≤ t) (ht0 : t < 0) :
      r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    have ht : (t,t) ∈ D := ⟨htu,le_rfl,ht0⟩
    have H := hData.2 (t,t) ht rfl
    exact ⟨(hData.1 (t,t) ht).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩
  have hsm := RiiOwnerA.riiSm_of_global_solution hΛ huIn.2 hSol
    (fun p hu huv hv => by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hrad p ⟨hu,huv,hv⟩) hcentre
  exact ⟨hD,Ω,r,φ,hSol,hData,hRI,hDataRI,hCurve,hsm,hrad,hunique,hbounds⟩

end CriticalCollapse.RiiOwnerB
