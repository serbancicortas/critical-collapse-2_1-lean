module

public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.Rii283.CurveInputs

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set

/-- Graph node P:dv-phi-a-leading-asymptotic (arXiv v1 L.1364–1370, L.1427–1433):
the full source curve datum and C¹ trace regularity for every supplied centre-data
solution, with one cutoff for both signs of the canonical parameter. -/
theorem scalarTraces_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, ∀ hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n),
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      IsDoubleNullSolution 2 Λ RI Ω2 r φ →
      HasCenterData RI (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn RI
        (Phia285.sourceCurveDataConstant Λ hΛ c
          (Phia285.canonicalParameter_bounds hn hc).1
          (Phia285.canonicalParameter_bounds hn hc).2.1) Ω2 r φ ∧
      ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) ∧
      ContDiffOn ℝ 1 φC (Ico uIn 0) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := div_nonneg (by linarith) (by positivity)
  let cP := Real.sqrt q
  have hcP : cP ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  have hcN : (-cP) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by
    simpa only [neg_sq] using hcP
  let AP := Phia285.sourceCurveDataConstant Λ hΛ cP
    (Phia285.canonicalParameter_bounds hn hcP).1
    (Phia285.canonicalParameter_bounds hn hcP).2.1
  let AN := Phia285.sourceCurveDataConstant Λ hΛ (-cP)
    (Phia285.canonicalParameter_bounds hn hcN).1
    (Phia285.canonicalParameter_bounds hn hcN).2.1
  have hAP : 0 < AP := Phia285.sourceCurveDataConstant_pos ..
  have hAN : 0 < AN := Phia285.sourceCurveDataConstant_pos ..
  obtain ⟨UP, hUP, HP⟩ := Phia285.sourceCurveDataConstant_bounds Λ hΛ cP
    (Phia285.canonicalParameter_bounds hn hcP).1
    (Phia285.canonicalParameter_bounds hn hcP).2.1
  obtain ⟨UN, hUN, HN⟩ := Phia285.sourceCurveDataConstant_bounds Λ hΛ (-cP)
    (Phia285.canonicalParameter_bounds hn hcN).1
    (Phia285.canonicalParameter_bounds hn hcN).2.1
  obtain ⟨UCP, hUCP, HCP⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ AP hAP
  obtain ⟨UCN, hUCN, HCN⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ AN hAN
  refine ⟨min (min UP UN) (min UCP UCN), lt_min (lt_min hUP hUN) (lt_min hUCP hUCN), ?_⟩
  intro c hc uIn huIn Ω2 r φ RI θC φC hsol hctr
  have hsign : c = cP ∨ c = -cP := (sq_eq_sq_iff_eq_or_eq_neg).mp (hc.trans hcP.symm)
  have huP : uIn ∈ Ico (-UP) 0 :=
    ⟨by linarith [huIn.1, min_le_left (min UP UN) (min UCP UCN), min_le_left UP UN], huIn.2⟩
  have huN : uIn ∈ Ico (-UN) 0 :=
    ⟨by linarith [huIn.1, min_le_left (min UP UN) (min UCP UCN), min_le_right UP UN], huIn.2⟩
  have huCP : uIn ∈ Ico (-UCP) 0 :=
    ⟨by linarith [huIn.1, min_le_right (min UP UN) (min UCP UCN), min_le_left UCP UCN], huIn.2⟩
  have huCN : uIn ∈ Ico (-UCN) 0 :=
    ⟨by linarith [huIn.1, min_le_right (min UP UN) (min UCP UCN), min_le_right UCP UCN], huIn.2⟩
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  rcases hsign with rfl | rfl
  · have hd := HP uIn huP Ω2 r φ hsol hctr
    exact ⟨hd, Rii283.scalarApproxOnCurveC_trace_regularity hcne hΛ huIn.2 Ω2 r φ hsol
      (HCP cP hcP uIn huCP Ω2 r φ hd)⟩
  · have hd := HN uIn huN Ω2 r φ hsol hctr
    exact ⟨hd, Rii283.scalarApproxOnCurveC_trace_regularity hcne hΛ huIn.2 Ω2 r φ hsol
      (HCN (-cP) hcN uIn huCN Ω2 r φ hd)⟩

end CriticalCollapse.RiiOwnerA
