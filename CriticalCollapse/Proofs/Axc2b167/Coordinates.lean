module

public import CriticalCollapse.Proofs.Axc2b167.Axis
public import CriticalCollapse.Proofs.AxcEU2.ScalarReconstruction

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set Bnc04b Bnc04c Bnc04d Defs146 AxcK3Verified AxcLip AxcEU

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.760–762): the
source affine coordinate change preserves closed-domain C1 regularity
and sends the frozen first jets to minus the x jet and the y jet. -/
theorem gtCtAxc2b_coordinate_first_jets {uEdge η : ℝ} (hη : 0 < η)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (quadrant η)) :
    ContDiffOn ℝ 1 (fun p => f (axc2bFromNull uEdge p)) (bncQuadrant uEdge η) ∧
      ∀ p ∈ bncQuadrant uEdge η,
        partialU (bncQuadrant uEdge η) (fun p => f (axc2bFromNull uEdge p)) p =
          -partialU (quadrant η) f (axc2bFromNull uEdge p) ∧
        partialV (bncQuadrant uEdge η) (fun p => f (axc2bFromNull uEdge p)) p =
          partialV (quadrant η) f (axc2bFromNull uEdge p) := by
  have hm : MapsTo (axc2bFromNull uEdge) (bncQuadrant uEdge η) (quadrant η) := by
    intro p hp
    apply (gtCtAxc2b_toNull_mem (uEdge := uEdge)).mp
    rw [gtCtAxc2b_coordinates_inverse]
    exact hp
  have hc : ContDiff ℝ 1 (axc2bFromNull uEdge) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ => (uEdge-p.1,p.2-uEdge))
    fun_prop
  refine ⟨hf.comp hc.contDiffOn hm,?_⟩
  intro p hp
  have hd : HasFDerivAt (axc2bFromNull uEdge)
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub uEdge).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const uEdge)
  have hcomp := (hf.differentiableOn (by norm_num) _ (hm hp)).hasFDerivWithinAt.comp
    p hd.hasFDerivWithinAt hm
  have he := hcomp.fderivWithin ((bnc0904_closed_calculus uEdge hη).1 p hp)
  simp only [Function.comp_def] at he
  constructor
  · change fderivWithin ℝ _ _ p (1,0) = _
    rw [he]
    simp [ContinuousLinearMap.comp_apply,partialU]
    simpa using map_neg (fderivWithin ℝ f (quadrant η) (axc2bFromNull uEdge p)) ((1,0) : ℝ × ℝ)
  · change fderivWithin ℝ _ _ p (0,1) = _
    rw [he]
    simp [ContinuousLinearMap.comp_apply,partialV]

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.760–763,L.806):
the landed original C1 scalar reconstruction in the physical coordinates
has exactly its original P,Q fields as punctured within-domain first jets.
This supplies the identification inputs to the original-data assembly. -/
theorem gtCtAxc2b_original_scalar_first
    {e : Edges} {uEdge η ηe a E₀ PiBound G Λ corner : ℝ}
    (he : HasEdgeData e ηe a a E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀+G)*η ≤ (1/50)*a)
    (Q : Field η) (hIF : IsIFSystem e ηe Λ U Q)
    (hc : a*e.q₂ 0=a*e.p₁ 0) :
    let f := AxcEU2.scalarPrimitive (cornerExtension U.p (e.p₁ 0))
      (cornerExtension Q (e.q₂ 0)) corner
    let φ := fun p => f (axc2bFromNull uEdge p)
    ContDiffOn ℝ 1 φ (bncQuadrant uEdge η) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, partialU (bncPuncturedQuadrant uEdge η) φ p =
        cornerExtension U.p (e.p₁ 0) (axc2bFromNull uEdge p)) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, partialV (bncPuncturedQuadrant uEdge η) φ p =
        cornerExtension Q (e.q₂ 0) (axc2bFromNull uEdge p)) := by
  have hgeo' : (E₀+G)*η ≤ (1/50)*min a a := by simpa only [min_self] using hgeo
  obtain ⟨hf,hfP,hfQ⟩ := AxcEU2.ifSystem_scalar_C1 (corner := corner)
    he hη hηe U hU hgeo' Q hIF hc
  let f := AxcEU2.scalarPrimitive (cornerExtension U.p (e.p₁ 0))
    (cornerExtension Q (e.q₂ 0)) corner
  let φ := fun p => f (axc2bFromNull uEdge p)
  obtain ⟨hφ,hjets⟩ := gtCtAxc2b_coordinate_first_jets (uEdge := uEdge) hη hf
  have hS := (bnc0904_punctured_calculus uEdge hη).1
  have hrestrict := bnc0904_first_subset (S := bncPuncturedQuadrant uEdge η)
    (D := bncQuadrant uEdge η) sdiff_subset hS (hφ.differentiableOn (by norm_num))
  have hm (p : bncPuncturedQuadrant uEdge η) : axc2bFromNull uEdge p ∈ quadrant η := by
    apply (gtCtAxc2b_toNull_mem (uEdge := uEdge)).mp
    rw [gtCtAxc2b_coordinates_inverse]
    exact p.property.1
  refine ⟨hφ,?_,?_⟩
  · intro p
    have hr := hrestrict (1,0) p.property
    change partialU (bncPuncturedQuadrant uEdge η) φ p = partialU (bncQuadrant uEdge η) φ p at hr
    rw [hr,(hjets p p.property.1).1]
    exact hfP (hm p)
  · intro p
    have hr := hrestrict (0,1) p.property
    change partialV (bncPuncturedQuadrant uEdge η) φ p = partialV (bncQuadrant uEdge η) φ p at hr
    rw [hr,(hjets p p.property.1).2]
    exact hfQ (hm p)

end CriticalCollapse.Axc2b167
