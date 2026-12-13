module

public import CriticalCollapse.Proofs.Phia285.TraceExport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set

/-- Graph node RR-65-1, source-data helper (arXiv v1 L.1364–1370):
enlarging the fixed curve-data constant preserves every source clause. -/
theorem rr651_curveData_mono {c Λ uIn A B : ℝ} {S : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hAB : A ≤ B)
    (h : HasCurveCData c Λ uIn S A Ω r φ) :
    HasCurveCData c Λ uIn S B Ω r φ := by
  intro p hp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h p hp
  refine ⟨h0.trans ?_,h1.trans ?_,h2.trans ?_,h3.trans ?_,
    h4.trans ?_,h5.trans ?_,h6.trans ?_,h7.trans ?_⟩ <;> gcongr

/-- Graph node RR-65-1, actual background data supplier
(arXiv v1 L.1364–1370): choose one source curve constant and cutoff before
either canonical sign, the initial cone and every centre-data solution.
All eight curve-data clauses are proved internally from Region I. -/
theorem rr651_uniformCurveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ := by
  let q : ℝ := (2*(n : ℝ)-1)/(2*n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by positivity)
  let c0 := Real.sqrt q
  have hc0 : c0^2 = (2*(n : ℝ)-1)/(2*n) := Real.sq_sqrt hq.le
  have hcN : (-c0)^2 = (2*(n : ℝ)-1)/(2*n) := by simpa only [neg_sq] using hc0
  have hP := Phia285.canonicalParameter_bounds hn hc0
  have hN := Phia285.canonicalParameter_bounds hn hcN
  let AP := Phia285.sourceCurveDataConstant Λ hΛ c0 hP.1 hP.2.1
  let AN := Phia285.sourceCurveDataConstant Λ hΛ (-c0) hN.1 hN.2.1
  have hAP : 0 < AP := Phia285.sourceCurveDataConstant_pos Λ hΛ c0 hP.1 hP.2.1
  have hAN : 0 < AN := Phia285.sourceCurveDataConstant_pos Λ hΛ (-c0) hN.1 hN.2.1
  obtain ⟨UP,hUP,HP⟩ := Phia285.sourceCurveDataConstant_bounds Λ hΛ c0 hP.1 hP.2.1
  obtain ⟨UN,hUN,HN⟩ := Phia285.sourceCurveDataConstant_bounds Λ hΛ (-c0) hN.1 hN.2.1
  refine ⟨AP+AN,add_pos hAP hAN,min UP UN,lt_min hUP hUN,?_⟩
  intro c hc uIn huIn Ω r φ hs hd
  have hsign : c = c0 ∨ c = -c0 := by
    have hp : 0 < c0 := Real.sqrt_pos.mpr hq
    rcases le_or_gt 0 c with h | h
    · left; nlinarith only [hc,hc0,h,hp]
    · right; nlinarith only [hc,hc0,h,hp]
  rcases hsign with rfl | rfl
  · apply rr651_curveData_mono (le_add_of_nonneg_right hAN.le)
    exact HP uIn ⟨by linarith [huIn.1,min_le_left UP UN],huIn.2⟩ Ω r φ hs hd
  · apply rr651_curveData_mono (le_add_of_nonneg_left hAP.le)
    exact HN uIn ⟨by linarith [huIn.1,min_le_right UP UN],huIn.2⟩ Ω r φ hs hd

end CriticalCollapse.RrChainA
