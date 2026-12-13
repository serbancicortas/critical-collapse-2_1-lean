module

public import CriticalCollapse.Proofs.Axc2b167.Axis

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.761,L.806):
the actual slope deviations are linear in distance from c, with the C3
norm selected on the original quadrant, not on a point-dependent domain. -/
theorem gtCtAxc2b_slopes_vertex_rate {uEdge η a : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η))
    (hU : partialU (bncQuadrant uEdge η) r (uEdge,uEdge) = -a)
    (hV : partialV (bncQuadrant uEdge η) r (uEdge,uEdge) = a)
    (p : bncPuncturedQuadrant uEdge η) :
    let K := 2*Inv.fieldCkNorm 3 (bncQuadrant uEdge η) r
    let δ := max (uEdge-p.val.1) (p.val.2-uEdge)
    |-partialU (bncQuadrant uEdge η) r p-a| ≤ K*δ ∧
      |partialV (bncQuadrant uEdge η) r p-a| ≤ K*δ := by
  let δ := max (uEdge-p.val.1) (p.val.2-uEdge)
  have hδ : 0 < δ := by
    by_contra hn
    have hx := le_max_left (uEdge-p.val.1) (p.val.2-uEdge)
    have hy := le_max_right (uEdge-p.val.1) (p.val.2-uEdge)
    exact p.property.2 (Prod.ext (by linarith [p.property.1.1.2])
      (by linarith [p.property.1.2.1]))
  have hδη : δ ≤ η := max_le (by linarith [p.property.1.1.1]) (by linarith [p.property.1.2.2])
  have hpδ : p.val ∈ bncQuadrant uEdge δ :=
    ⟨⟨by have := le_max_left (uEdge-p.val.1) (p.val.2-uEdge); linarith,p.property.1.1.2⟩,
      ⟨p.property.1.2.1,by have := le_max_right (uEdge-p.val.1) (p.val.2-uEdge); linarith⟩⟩
  have hh := gtCtAxc2b_slope_bound_c3Norm hη hr hU hV hδ hδη hpδ
  have hs : bncQuadrant uEdge δ ⊆ bncQuadrant uEdge η := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1],hq.1.2⟩,⟨hq.2.1,by linarith [hq.2.2]⟩⟩
  have hS := (bnc0904_closed_calculus uEdge hδ).1
  have eU := bnc0904_first_subset hs hS (hr.differentiableOn (by norm_num)) (1,0) hpδ
  have eV := bnc0904_first_subset hs hS (hr.differentiableOn (by norm_num)) (0,1) hpδ
  change partialU (bncQuadrant uEdge δ) r p = partialU (bncQuadrant uEdge η) r p at eU
  change partialV (bncQuadrant uEdge δ) r p = partialV (bncQuadrant uEdge η) r p at eV
  rwa [eU,eV] at hh

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.762–763,L.806),
algebraic assembly from the C1 step: linear vertex bounds for P,Q and
C3 radius regularity make the actual mixed jet bounded. This proves its
bounded carrier membership rather than assuming a second scalar jet bound. -/
theorem gtCtAxc2b_mixed_field_of_vertex_bounds
    {uEdge η a m M C p0 q0 : ℝ} (hη : 0 < η) (ha : 0 < a) (hC : 0 ≤ C)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hm : a/2 ≤ m) (hM : M ≤ 2*a)
    (hU : partialU (bncQuadrant uEdge η) r (uEdge,uEdge) = -a)
    (hV : partialV (bncQuadrant uEdge η) r (uEdge,uEdge) = a)
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hc : a*q0=a*p0)
    (hvertex : ∀ p : bncPuncturedQuadrant uEdge η,
      |partialU (bncPuncturedQuadrant uEdge η) φ p-p0| ≤ C*max (uEdge-p.val.1) (p.val.2-uEdge) ∧
      |partialV (bncPuncturedQuadrant uEdge η) φ p-q0| ≤ C*max (uEdge-p.val.1) (p.val.2-uEdge))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) :
    ∃ M0 : QuadrantFields uEdge η, Continuous (fun p => M0 p) ∧
      ∀ p : bncPuncturedQuadrant uEdge η,
        M0 p = partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p := by
  let D := bncPuncturedQuadrant uEdge η
  let K := 2*Inv.fieldCkNorm 3 (bncQuadrant uEdge η) r
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (Inv.fieldCkNorm_nonneg _ _ _)
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  have hr : ContDiffOn ℝ 2 r D := (g.regular.of_le (by norm_num)).mono sdiff_subset
  have hb : ∀ p : bncPuncturedQuadrant uEdge η,
      |partialU D (partialV D φ) p| ≤ 4*C+(|p0|+|q0|)*K/a := by
    intro p
    let δ := max (uEdge-p.val.1) (p.val.2-uEdge)
    have hδ : 0 < δ := by
      by_contra hn
      have hx := le_max_left (uEdge-p.val.1) (p.val.2-uEdge)
      have hy := le_max_right (uEdge-p.val.1) (p.val.2-uEdge)
      exact p.property.2 (Prod.ext (by linarith [p.property.1.1.2])
        (by linarith [p.property.1.2.1]))
    have hfirst := bnc0904_first_subset (S := D) (D := bncQuadrant uEdge η)
      sdiff_subset hD (g.regular.differentiableOn (by norm_num))
    have eU := hfirst (1,0) p.property
    have eV := hfirst (0,1) p.property
    change partialU D r p = partialU (bncQuadrant uEdge η) r p at eU
    change partialV D r p = partialV (bncQuadrant uEdge η) r p at eV
    obtain ⟨hsU,hsV⟩ := g.slopes p p.property.1
    obtain ⟨hda,hdb⟩ := gtCtAxc2b_slopes_vertex_rate hη g.regular hU hV p
    have hgap : δ ≤ p.val.2-p.val.1 := max_le
      (by linarith [p.property.1.2.1]) (by linarith [p.property.1.1.2])
    have hrad : a*δ/2 ≤ r p := by
      have hh := (bnc0904_radius_comparison g p.property.1).1
      nlinarith [mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ a/2)]
    have hbound := gtCtAxc2b_waveQuotient_bound ha hC hK hδ hrad
      (A := partialV D r p) (B := -partialU D r p)
      (by rw [eV]; exact ⟨hm.trans hsV.2.1,hsV.2.2.trans hM⟩)
      (by rw [eU]; exact ⟨hm.trans hsU,hsV.1.trans hM⟩)
      (by rw [eV]; exact hdb) (by rw [eU]; exact hda) hc (hvertex p).1 (hvertex p).2
    have hw := hWave p p.property
    have hrp := bnc0904_radius_positive g p.property
    have he : (-partialU D r p*partialV D φ p-partialV D r p*partialU D φ p)/(2*r p) =
        partialU D (partialV D φ) p := by
      apply (div_eq_iff (by positivity : 2*r p ≠ 0)).mpr
      linarith [hw]
    rwa [he] at hbound
  let M0 : QuadrantFields uEdge η :=
    ⟨fun p => partialU D (partialV D φ) p,(bnc0904_boundedFields_iff _).mpr ⟨_,hb⟩⟩
  refine ⟨M0,?_,fun _ => rfl⟩
  exact (gtCtAxc2b_sources_continuous hD hr hφ).2.2.1.comp_continuous
    continuous_subtype_val (fun p => p.property)

end CriticalCollapse.Axc2b167
