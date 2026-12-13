module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGlobal
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCenterData
public import CriticalCollapse.Proofs.RiiOwnerA.SmoothFromContinuation
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull Riabc272 Riixi300
open scoped ContDiff

/-- Graph node RII-SM (RII-MAIN-GAPS §6.4–6.5, arXiv v1 L.1738):
the unique actual logarithmic-centre-data solution exists and is C-infinity
on the entire centre continuation domain, including C and the relative
boundary. The required global C² continuation is constructed internally by
the actual four-functional bootstrap. No cutoff-solution family, selected
fragment of RII-BC, or higher-order threshold is assumed. -/
theorem riiSm (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) →
      ∀ uIn ∈ Ico (-U) 0,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      D = regionI c Λ uIn ∪ regionII c Λ uIn ∧
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ D Ω r φ ∧ HasCenterData D (phiCenterLog c) Ω r φ ∧
        (∀ p ∈ D, (p.2-p.1)/4 ≤ r p) ∧
        (ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D) ∧
        (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ D Ω' r' φ' → HasCenterData D (phiCenterLog c) Ω' r' φ' →
          EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D) := by
  obtain ⟨UI,hUI,A,hA,HRI⟩ := Rii295.bootstrapSetupAndInitialII n hn Λ hΛ
  obtain ⟨UG,hUG,HG⟩ := riiBc_global_from_regionI n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2*n)
  let K : ℝ := (4 : ℝ) ^ (-2-1/(2*q)) * |Λ| ^ (1/q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3/4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hK : 0 < K := by dsimp [K]; have hL := abs_pos.mpr hΛ.ne; positivity
  let U₀ := bootstrapThreshold Λ q K
  have hU₀ : 0 < U₀ := riaBc_threshold_positive hΛ hqlo hqhi hK
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UI,UG,U₀] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn D
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1,HU UI (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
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
  have hRID : regionI c Λ uIn ⊆ D := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
  have hData : HasCenterData D (phiCenterLog c) Ω r φ :=
    riiBc_centerData_of_regionI hSol hRI hDataI hRID heI.1 heI.2.1 heI.2.2 hcurve
      (fun p hu huv hv => hrad p ⟨hu,huv,hv⟩)
  have hsm := riiSm_of_global_solution hΛ huIn.2 hSol
    (fun p hu huv hv => by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hrad p ⟨hu,huv,hv⟩) hcentre
  refine ⟨Ω,r,φ,hSol,hData,hrad,hsm,?_⟩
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
