module

public import CriticalCollapse.Proofs.RiiOwnerA.A3Gamma
public import CriticalCollapse.Proofs.RiiOwnerA.RelativeAlgebra
public import CriticalCollapse.Proofs.Riia291.CoefficientBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#preliminary-bounds-II and the
A1/A2 energy improvements (arXiv v1 L.1609, L.1645): the consumers' existing
preliminary remainder implies a positive source radius throughout every
bootstrap rectangle at one parameter-only cutoff. No positivity premise is
added to the isolated difference-equation node. -/
theorem bootstrap_radius_lower (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let S := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV S r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV S r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ E, |p.1| / 4 ≤ r p := by
  obtain ⟨UP, hUP, Cr, hCr, HP⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : -1 < q := by dsimp [q]; have H : 0 < (2 * (n : ℝ) - 1) / (2 * n) := div_pos (by linarith) (by positivity); linarith
  obtain ⟨UL, hUL, HL⟩ := Riia291.radius_lower_uniform q Cr hq hCr
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [UP, UR, UC, UL] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E S hSol hDataRI hBoot
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, HU UP (by simp)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, HU UR (by simp)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, HU UC (by simp)], huIn.2⟩
  have hRI := HR c hc uIn huR S Ω2 r φ subset_union_left hSol
  have hcurve := HC c hc uIn huC Ω2 r φ hDataRI
  have hData : HasCurveCData c Λ uIn S A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 subset_union_left (fun p hp => (hcurve p hp).1) hDataRI
  have hBootRect : ∀ p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde,
      |Ω2 p / partialV S r p - gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ))⁻¹ ∧
      |partialV S r p - dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    intro p hp
    simpa only [Real.rpow_two] using hBoot p hp
  have HPre := HP c hc uIn huP S Ω2 r φ uTilde vTilde hTilde
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact subset_union_right) hSol hData hBootRect
  intro p hp
  have hp' : p ∈ Rii283.regionIIUVRect c Λ uIn uTilde vTilde := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hp
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
  have hxL : |p.1| ≤ UL := by
    rw [abs_of_neg hp.1.2.1]
    linarith [hp.1.1, huIn.1, HU UL (by simp)]
  apply HL |p.1| (r p) hx hxL
  have H := (HPre p hp').2.2.2.2.2.2.1
  simpa only [hc, abs_of_neg hp.1.2.1] using H

end CriticalCollapse.RiiOwnerA
