module

public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction
public import CriticalCollapse.Proofs.RiiOwnerA.GlobalBootstrap

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull Riabc272 Riixi300

/-- Graph node P:main-proposition-region-ii#bootstrap-closure-II and its
scalar consumers: the caller's actual global centre-data solution has both
source restrictions, the complete RI centre datum, the actual matching
curve geometry and all four global half-bootstrap inequalities. -/
theorem globalBootstrap_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let RI := regionI c Λ uIn
      let P := regionIIV n c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φa := phiA c Λ θC (fun u => φ (u,vCurve c Λ u))
      IsDoubleNullSolution 2 Λ RI Ω2 r φ ∧ HasCenterData RI (phiCenterLog c) Ω2 r φ ∧
      IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ ∧
      (∀ u ∈ Ico uIn 0, u < vCurve c Λ u) ∧
      ∀ p ∈ regionII c Λ uIn, ∀ i,
        RiiOwnerA.bootstrapQII n c Λ D P Ω2 r φ φa i p ≤ 1/2 := by
  obtain ⟨UR,hUR,HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UB,hUB,HB⟩ := RiiOwnerA.riiBc_global_bootstrap n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2*n)
  let K : ℝ := (4 : ℝ) ^ (-2-1/(2*q)) * |Λ| ^ (1/q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3/4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hK : 0 < K := by dsimp [K]; have hL := abs_pos.mpr hΛ.ne; positivity
  let Ubase := bootstrapThreshold Λ q K
  have hUbase : 0 < Ubase := riaBc_threshold_positive hΛ hqlo hqhi hK
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [UR,UB,Ubase] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,HU UR (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,HU UB (by simp)],huIn.2⟩
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hKc : Riid288.curveK c Λ = K := by unfold Riid288.curveK zC K; rw [hc]
  have huBase : uIn ∈ Ico (-bootstrapThreshold Λ (c^2) (Riid288.curveK c Λ)) 0 := by
    refine ⟨?_,huIn.2⟩
    rw [hKc,hc]
    linarith [huIn.1,HU Ubase (by simp)]
  have hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u := by
    intro u hu
    have H := Riid288.curveC_mem_regionI hΛ hcB.1 hcB.2.1 huBase
      ((Riid288.mem_curveC_iff_vCurve (p := (u,vCurve c Λ u))).mpr ⟨hu,rfl⟩)
    exact H.2.2.2.2.1
  have hRID : regionI c Λ uIn ⊆ D := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
  have hRII : regionII c Λ uIn ⊆ D := by
    intro p hp
    exact ⟨hp.1,(hcurve p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  have hRI := HR c hc uIn huR D Ω2 r φ hRID hSol
  have hRIData := centerData_restrict hSol hRI.2.1 hRID hData
  have hhalf := HB c hc uIn huB Ω2 r φ hRI hRIData hCurve hSol hData hcurve
  exact ⟨hRI,hRIData,Model2.isDoubleNullSolution_mono hSol hRII
    (Phias301.regionII_uniqueDiffOn hcB.2.2 hΛ),hcurve,hhalf⟩

end CriticalCollapse.RiiOwnerB
