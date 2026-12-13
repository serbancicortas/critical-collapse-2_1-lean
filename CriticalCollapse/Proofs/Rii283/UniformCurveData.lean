module

public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1364–1370, L.1439–1441): increasing the common curve-data constant preserves
all eight source trace inequalities. -/
lemma hasCurveCData_mono {c Λ uIn A B : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hAB : A ≤ B)
    (h : HasCurveCData c Λ uIn D A Ω2 r φ) :
    HasCurveCData c Λ uIn D B Ω2 r φ := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h p hp
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_, h5.trans ?_,
    h6.trans ?_, h7.trans ?_, h8.trans ?_⟩
  all_goals exact mul_le_mul_of_nonneg_right hAB (by positivity)

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1364–1370, L.1439–1441): the landed data-on-`𝒞` predecessor has a single
cutoff and data constant for both signs of the canonical parameter, chosen from `n,Λ`. -/
theorem uniformCurveCData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ A > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω2 r φ) ∧
        HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ ∧
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
  have hns : (-Real.sqrt q) ^ 2 = q := by simpa using hs
  obtain ⟨Up, hUp, Ap, hAp, Hp⟩ := Riid288.mainPropositionRegionII_dataOnCurveC Λ hΛ
    (Real.sqrt q) (by rwa [hs]) (by rwa [hs])
  obtain ⟨Um, hUm, Am, hAm, Hm⟩ := Riid288.mainPropositionRegionII_dataOnCurveC Λ hΛ
    (-Real.sqrt q) (by rwa [hns]) (by rwa [hns])
  refine ⟨min Up Um, lt_min hUp hUm, max Ap Am, lt_max_of_lt_left hAp, ?_⟩
  intro c hc uIn huIn
  have hcc : c = Real.sqrt q ∨ c = -Real.sqrt q := by
    apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    rw [hs]
    exact hc
  rcases hcc with rfl | rfl
  · obtain ⟨Ω2, r, φ, hsol, hctr, hd⟩ := Hp uIn
      ⟨by linarith [huIn.1, min_le_left Up Um], huIn.2⟩
    exact ⟨Ω2, r, φ, hsol, hctr, hasCurveCData_mono (le_max_left Ap Am) hd⟩
  · obtain ⟨Ω2, r, φ, hsol, hctr, hd⟩ := Hm uIn
      ⟨by linarith [huIn.1, min_le_right Up Um], huIn.2⟩
    exact ⟨Ω2, r, φ, hsol, hctr, hasCurveCData_mono (le_max_right Ap Am) hd⟩

end CriticalCollapse.Rii283
