module

public import CriticalCollapse.Proofs.Defs146.Axc2bClassicalSolve
public import CriticalCollapse.Proofs.Defs146.Axc2bTransport

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.786,L.806): the
sources l1,l2 involve only first scalar derivatives. Closed-domain C1 of
phi and C2 of r therefore give continuous sources without scalar C2. -/
theorem gtCtAxc2b_firstOrder_sources_continuous {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 1 φ D) :
    ContinuousOn (axc2bL1 D r φ) D ∧ ContinuousOn (axc2bL2 D r φ) D := by
  have hru := Calc.contDiffOn_partialU hD hr
  have hrv := Calc.contDiffOn_partialV hD hr
  have hP := (Calc.contDiffOn_partialU (n := 0) hD hφ).continuousOn
  have hQ := (Calc.contDiffOn_partialV (n := 0) hD hφ).continuousOn
  have hruu := (Calc.contDiffOn_partialU (n := 0) hD hru).continuousOn
  have hruv := (Calc.contDiffOn_partialU (n := 0) hD hrv).continuousOn
  have hrvu := (Calc.contDiffOn_partialV (n := 0) hD hru).continuousOn
  have hrvv := (Calc.contDiffOn_partialV (n := 0) hD hrv).continuousOn
  exact ⟨(hruu.neg.mul hQ).sub (hruv.mul hP),(hrvu.neg.mul hQ).sub (hrvv.mul hP)⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.786,L.806): select
the two source bounds on the original closed quadrant BEFORE choosing a
smaller eta. Within-domain source jets agree under restriction. -/
theorem gtCtAxc2b_firstOrder_sources_uniform {uEdge H : ℝ} (hH : 0 < H)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (bncQuadrant uEdge H))
    (hφ : ContDiffOn ℝ 1 φ (bncQuadrant uEdge H)) :
    ∃ B1 B2 : ℝ, ∀ η : ℝ, 0 < η → η ≤ H → ∀ p ∈ bncQuadrant uEdge η,
      |axc2bL1 (bncQuadrant uEdge η) r φ p| ≤ B1 ∧
      |axc2bL2 (bncQuadrant uEdge η) r φ p| ≤ B2 := by
  have hD := (bnc0904_closed_calculus uEdge hH).1
  have hc := (bnc0904_closed_calculus uEdge hH).2
  obtain ⟨hL1,hL2⟩ := gtCtAxc2b_firstOrder_sources_continuous hD hr hφ
  obtain ⟨B1,hB1⟩ := hc.exists_bound_of_continuousOn hL1
  obtain ⟨B2,hB2⟩ := hc.exists_bound_of_continuousOn hL2
  refine ⟨B1,B2,?_⟩
  intro η hη hηH p hp
  have hsub : bncQuadrant uEdge η ⊆ bncQuadrant uEdge H := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,⟨hq.2.1,by linarith [hq.2.2]⟩⟩
  have hS := (bnc0904_closed_calculus uEdge hη).1
  have h1φ := bnc0904_first_subset hsub hS (hφ.differentiableOn (by norm_num))
  have h2r := bnc0904_second_subset hsub hS hD hr
  have eU (f : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : partialU E f = Ode4.jetPartial E (1,0) f := rfl
  have eV (f : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) : partialV E f = Ode4.jetPartial E (0,1) f := rfl
  have he1 : axc2bL1 (bncQuadrant uEdge η) r φ p = axc2bL1 (bncQuadrant uEdge H) r φ p := by
    simp only [axc2bL1,eU,eV,h2r (1,0) (1,0) hp,h2r (1,0) (0,1) hp,
      h1φ (0,1) hp,h1φ (1,0) hp]
  have he2 : axc2bL2 (bncQuadrant uEdge η) r φ p = axc2bL2 (bncQuadrant uEdge H) r φ p := by
    simp only [axc2bL2,eU,eV,h2r (0,1) (1,0) hp,h2r (0,1) (0,1) hp,
      h1φ (0,1) hp,h1φ (1,0) hp]
  rw [he1,he2]
  exact ⟨by simpa only [Real.norm_eq_abs] using hB1 p (hsub hp),
    by simpa only [Real.norm_eq_abs] using hB2 p (hsub hp)⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781,L.806): C2
prescribed scalar traces give continuous and bounded actual tangential
second derivatives on the closed edge, with one-sided endpoint derivatives. -/
theorem gtCtAxc2b_tangential_second {l h : ℝ} (hlh : l < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc l h)) :
    ContinuousOn (derivWithin (derivWithin f (Icc l h)) (Icc l h)) (Icc l h) ∧
      ∃ B : ℝ, ∀ t ∈ Icc l h,
        |derivWithin (derivWithin f (Icc l h)) (Icc l h) t| ≤ B := by
  have h1 := hf.derivWithin (m := 1) (uniqueDiffOn_Icc hlh) (by norm_num)
  have h2 := h1.derivWithin (m := 0) (uniqueDiffOn_Icc hlh) (by norm_num)
  have hc := h2.continuousOn
  refine ⟨hc,?_⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨B,fun t ht => by simpa only [Real.norm_eq_abs] using hB t ht⟩

end CriticalCollapse.Defs146
