module

public import CriticalCollapse.Proofs.RiiOwnerB.C0ActualSource
public import CriticalCollapse.Proofs.RiiOwnerB.CenterRestriction
public import CriticalCollapse.Proofs.RiiOwnerA.GlobalBootstrap
public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull Riabc272 Riixi300

/-- Graph node RII-C0B (RII-MAIN-GAPS §5.2): the full C0B conclusion for
any actual global centre-data solution. The bootstrap estimates are proved
internally using the four-functional source continuation. A is the standing
coefficient of the caller's complete curve datum and precedes U,C. -/
theorem riiC0B_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let w := Eiib299.chartW n
      let R : ℝ × ℝ → ℝ := fun p => r (w p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (w p)
      (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) := by
  obtain ⟨U0,hU0,C,hC,HC0⟩ := riiC0B_actual_source n hn Λ hΛ A hA
  obtain ⟨UR,hUR,HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UB,hUB,HB⟩ := RiiOwnerA.riiBc_global_bootstrap n hn Λ hΛ A hA
  obtain ⟨UT,hUT,HT⟩ := RiiOwnerA.bootstrapQII_geometric_sublevels n hn Λ hΛ
  let q : ℝ := (2 * (n : ℝ) - 1) / (2*n)
  let K : ℝ := (4 : ℝ) ^ (-2-1/(2*q)) * |Λ| ^ (1/q)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3/4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hK : 0 < K := by dsimp [K]; have hL := abs_pos.mpr hΛ.ne; positivity
  let Ubase := bootstrapThreshold Λ q K
  have hUbase : 0 < Ubase := riaBc_threshold_positive hΛ hqlo hqhi hK
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [U0,UR,UB,UT,Ubase] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1,HU UR (by simp)],huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,HU UB (by simp)],huIn.2⟩
  have huT : uIn ∈ Ico (-UT) 0 := ⟨by linarith [huIn.1,HU UT (by simp)],huIn.2⟩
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
  apply HC0 c hc uIn hu0 D Ω2 r φ hRID hRII hSol hCurve
  intro p hp
  have H := HT c hc uIn huT D (regionIIV n c Λ uIn) Ω2 r φ
    (phiA c Λ (fun v => Real.sqrt (r (uCurve c Λ v,v)) *
      partialV (regionI c Λ uIn) φ (uCurve c Λ v,v) /
        partialV (regionI c Λ uIn) r (uCurve c Λ v,v)) (fun u => φ (u,vCurve c Λ u)))
    p hp ((hhalf p hp 2).trans (by norm_num)) ((hhalf p hp 3).trans (by norm_num))
  exact ⟨H.2.2.1,H.2.2.2⟩

/-- Graph node RII-C0B (RII-MAIN-GAPS §5.2): the actual source
continuation and all four C0 comparisons, with compatible radius and incoming
radius-derivative extensions. The same source datum is selected before U,C
and every canonical sign, field and point. -/
theorem riiC0B (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω2 r φ ∧ HasCenterData D (phiCenterLog c) Ω2 r φ ∧
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ ∧
      let P := regionIIV n c Λ uIn
      let w := Eiib299.chartW n
      let R : ℝ × ℝ → ℝ := fun p => r (w p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (w p)
      (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) := by
  obtain ⟨A,hA,UB,hUB,CB,hCB,HB⟩ := bootstrapClosureII n hn Λ hΛ
  obtain ⟨UC,hUC,C,hC,HC⟩ := riiC0B_of_centerData n hn Λ hΛ A hA
  refine ⟨A,hA,min UB UC,lt_min hUB hUC,C,hC,?_⟩
  intro c hc uIn huIn D
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,min_le_left UB UC],huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,min_le_right UB UC],huIn.2⟩
  obtain ⟨_,Ω2,r,φ,hSol,hData,_,_,hCurve,_,_,_,_⟩ := HB c hc uIn huB
  exact ⟨Ω2,r,φ,hSol,hData,hCurve,HC c hc uIn huC Ω2 r φ hSol hData hCurve⟩

end CriticalCollapse.RiiOwnerB
