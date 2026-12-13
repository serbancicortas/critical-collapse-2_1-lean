module

public import CriticalCollapse.Proofs.Defs146.Axc2bQuadrant

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Filter Topology MeasureTheory Bnc04b

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.786): the lower
sources and all three actual second jets are continuous on their domain.
This uses C2 within the domain, with no extension across its boundary. -/
theorem gtCtAxc2b_sources_continuous {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D) :
    ContinuousOn (axc2bL1 D r φ) D ∧ ContinuousOn (axc2bL2 D r φ) D ∧
    ContinuousOn (partialU D (partialV D φ)) D ∧
    ContinuousOn (partialV D (partialV D φ)) D ∧
    ContinuousOn (partialU D (partialU D φ)) D := by
  have hru := Calc.contDiffOn_partialU hD hr
  have hrv := Calc.contDiffOn_partialV hD hr
  have hP := Calc.contDiffOn_partialU hD hφ
  have hQ := Calc.contDiffOn_partialV hD hφ
  have hruu := (Calc.contDiffOn_partialU (n := 0) hD hru).continuousOn
  have hruv := (Calc.contDiffOn_partialU (n := 0) hD hrv).continuousOn
  have hrvu := (Calc.contDiffOn_partialV (n := 0) hD hru).continuousOn
  have hrvv := (Calc.contDiffOn_partialV (n := 0) hD hrv).continuousOn
  exact ⟨(hruu.neg.mul hQ.continuousOn).sub (hruv.mul hP.continuousOn),
    (hrvu.neg.mul hQ.continuousOn).sub (hrvv.mul hP.continuousOn),
    (Calc.contDiffOn_partialU (n := 0) hD hQ).continuousOn,
    (Calc.contDiffOn_partialV (n := 0) hD hQ).continuousOn,
    (Calc.contDiffOn_partialU (n := 0) hD hP).continuousOn⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–796):
vertical transport from E1 for the actual M and P1, at every point whose
vertical characteristic avoids the deleted corner. The two horizontal-axis
endpoints are included. -/
theorem gtCtAxc2b_vertical_transport {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ bncPuncturedQuadrant uEdge η) (hleft : p.1 < uEdge) :
    let D := bncPuncturedQuadrant uEdge η
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    ((r p)^(3/2:ℝ)*M p = (r (p.1,uEdge))^(3/2:ℝ)*M (p.1,uEdge) +
      ∫ v in uEdge..p.2, (r (p.1,v))^(1/2:ℝ)*
        (-U r (p.1,v)*V (V φ) (p.1,v) + axc2bL2 D r φ (p.1,v))/2) ∧
    ((r p)^(1/2:ℝ)*U (U φ) p = (r (p.1,uEdge))^(1/2:ℝ)*U (U φ) (p.1,uEdge) +
      ∫ v in uEdge..p.2, (r (p.1,v))^(-(1/2):ℝ)*
        (-3*U r (p.1,v)*M (p.1,v) + axc2bL1 D r φ (p.1,v))/2) := by
  let D := bncPuncturedQuadrant uEdge η
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  obtain ⟨hL1,hL2,hM,hQ1,hP1⟩ := gtCtAxc2b_sources_continuous hD hr hφ
  have hm : MapsTo (fun v => (p.1,v)) (Icc uEdge p.2) D := by
    intro v hv
    refine ⟨⟨hp.1.1,⟨hv.1,hv.2.trans hp.1.2.2⟩⟩,?_⟩
    intro he
    have := congrArg Prod.fst he
    change p.1 = uEdge at this
    linarith
  have hc (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f D) :
      ContinuousOn (fun v => f (p.1,v)) (Icc uEdge p.2) :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hrc := hc r hr.continuousOn
  have hrne : ∀ v ∈ Icc uEdge p.2, r (p.1,v) ≠ 0 :=
    fun v hv => (hrpos _ (hm hv)).ne'
  have cwM := (hrc.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ)≤3/2))).mul
    (hc _ hM)
  have cwP := (hrc.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ)≤1/2))).mul
    (hc _ hP1)
  have cUr := hc _ (Calc.contDiffOn_partialU hD hr).continuousOn
  have cF2 := ((hrc.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ)≤1/2))).mul
    ((cUr.neg.mul (hc _ hQ1)).add (hc _ hL2))).div_const 2
  have cF1 := ((hrc.rpow_const (p := -(1/2:ℝ)) (fun v hv => Or.inl (hrne v hv))).mul
    (((cUr.const_mul (-3)).mul (hc _ hM)).add (hc _ hL1))).div_const 2
  have hcEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1.2.1 cwM
    (fun v hv => (gtCtAxc2b_equations_punctured hη hr hφ hrpos hWave
      (hm (Ioo_subset_Icc_self hv))).1.hasDerivAt
        (Icc_mem_nhds hv.1 (lt_of_lt_of_le hv.2 hp.1.2.2)))
    (cF2.intervalIntegrable_of_Icc hp.1.2.1)
  have heEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1.2.1 cwP
    (fun v hv => (gtCtAxc2b_equations_punctured hη hr hφ hrpos hWave
      (hm (Ioo_subset_Icc_self hv))).2.2.hasDerivAt
        (Icc_mem_nhds hv.1 (lt_of_lt_of_le hv.2 hp.1.2.2)))
    (cF1.intervalIntegrable_of_Icc hp.1.2.1)
  simp only [Pi.mul_apply,Prod.eta] at hcEq heEq
  dsimp only at hcEq heEq ⊢
  exact ⟨by linarith [hcEq],by linarith [heEq]⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–796):
horizontal transport from E2 for the actual Q1, on every characteristic
which avoids the deleted corner. The sign is the source x orientation. -/
theorem gtCtAxc2b_horizontal_transport {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ bncPuncturedQuadrant uEdge η) (htop : uEdge < p.2) :
    let D := bncPuncturedQuadrant uEdge η
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    (r p)^(1/2:ℝ)*V (V φ) p = (r (uEdge,p.2))^(1/2:ℝ)*V (V φ) (uEdge,p.2) +
      ∫ u in p.1..uEdge, (r (u,p.2))^(-(1/2):ℝ)*
        (3*V r (u,p.2)*M (u,p.2) - axc2bL2 D r φ (u,p.2))/2 := by
  let D := bncPuncturedQuadrant uEdge η
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  obtain ⟨_,hL2,hM,hQ1,_⟩ := gtCtAxc2b_sources_continuous hD hr hφ
  have hm : MapsTo (fun u => (u,p.2)) (Icc p.1 uEdge) D := by
    intro u hu
    refine ⟨⟨⟨hp.1.1.1.trans hu.1,hu.2⟩,hp.1.2⟩,?_⟩
    intro he
    have := congrArg Prod.snd he
    change p.2 = uEdge at this
    linarith
  have hc (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f D) :
      ContinuousOn (fun u => f (u,p.2)) (Icc p.1 uEdge) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn hm
  have hrc := hc r hr.continuousOn
  have hrne : ∀ u ∈ Icc p.1 uEdge, r (u,p.2) ≠ 0 :=
    fun u hu => (hrpos _ (hm hu)).ne'
  have cwQ := (hrc.rpow_const (fun _ _ => Or.inr (by norm_num : (0:ℝ)≤1/2))).mul (hc _ hQ1)
  have cVr := hc _ (Calc.contDiffOn_partialV hD hr).continuousOn
  have cF := ((hrc.rpow_const (p := -(1/2:ℝ)) (fun u hu => Or.inl (hrne u hu))).mul
    (((cVr.const_mul (-3)).mul (hc _ hM)).add (hc _ hL2))).div_const 2
  have hdEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1.1.2 cwQ
    (fun u hu => (gtCtAxc2b_equations_punctured hη hr hφ hrpos hWave
      (hm (Ioo_subset_Icc_self hu))).2.1.hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hp.1.1.1 hu.1) hu.2))
    (cF.intervalIntegrable_of_Icc hp.1.1.2)
  have hneg : (∫ u in p.1..uEdge, (r (u,p.2))^(-(1/2):ℝ)*
      (-3*partialV D r (u,p.2)*partialU D (partialV D φ) (u,p.2) + axc2bL2 D r φ (u,p.2))/2) =
      -(∫ u in p.1..uEdge, (r (u,p.2))^(-(1/2):ℝ)*
      (3*partialV D r (u,p.2)*partialU D (partialV D φ) (u,p.2) - axc2bL2 D r φ (u,p.2))/2) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext u
    ring
  dsimp only at hdEq ⊢
  rw [hneg] at hdEq
  simp only [Pi.mul_apply,Prod.eta,D] at hdEq
  linarith

end CriticalCollapse.Defs146
