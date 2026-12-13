module

public import CriticalCollapse.Proofs.B05274.AffineBound

@[expose] public section
namespace CriticalCollapse.B05274
open Set Bnc04b Bnc04c Bnc04d Bnc04e GGGou2

/-- Graph node BNC09-05: lower word bounds
imply quantitative bounds for the actual Borel source data. -/
theorem bnc0905_actual_sources_norm {c η B : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant c η))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η)) (hB : 0 ≤ B)
    (hR : ∀ p ∈ bncQuadrant c η, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial (bncQuadrant c η) w r p| ≤ B)
    (hF : ∀ p ∈ bncQuadrant c η, ∀ w : List Bool, w.length ≤ 2 →
      |wordPartial (bncQuadrant c η) w φ p| ≤ B) :
    ‖(actualBorelSources hη hr hφ).1‖ ≤ 8*B^2 ∧
    ‖(actualBorelSources hη hr hφ).2.1‖ ≤ 8*B^2 ∧
    ‖(actualBorelSources hη hr hφ).2.2‖ ≤ 8*B^2 := by
  have h (p : bncPuncturedQuadrant c η) :=
    bnc0905_sources_bound hB (hR p p.property.1) (hF p p.property.1)
  exact ⟨bnc0905_borel_norm _ (by positivity) (fun p => (h p).1),
    bnc0905_borel_norm _ (by positivity) (fun p => (h p).2.1),
    bnc0905_borel_norm _ (by positivity) (fun p => (h p).2.2)⟩

/-- Graph node BNC09-05: the outgoing
edge words and incoming pure third scalar jet bound the actual Borel edge
profiles; the transversal outgoing jets are included explicitly. -/
theorem bnc0905_actual_edges_norm {c η E : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η))
    (hE : 0 ≤ E)
    (hOut : ∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial (bncQuadrant c η) w φ (u,c)| ≤ E)
    (hIn : ∀ v ∈ Icc c (c+η),
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) φ)) (c,v)| ≤ E) :
    ‖actualBorelEdges hη hφ‖ ≤ E := by
  have h2 : ‖(actualBorelEdges hη hφ).1.1‖ ≤ E := by
    apply bnc0905_borel_norm _ hE
    intro p
    simpa only [actualBorelEdges,closedBorelEdgeField,closedEdgeField,characteristicPoint,transportJets,wordPartial,ite_true,add_zero] using hOut p.val.1 p.property.1.1 [false,true,false] (by decide)
  have h3 : ‖(actualBorelEdges hη hφ).1.2‖ ≤ E := by
    apply bnc0905_borel_norm _ hE
    intro p
    simpa only [actualBorelEdges,closedBorelEdgeField,closedEdgeField,characteristicPoint,transportJets,Bool.false_eq_true,ite_false,sub_zero] using hIn p.val.2 p.property.1.2
  have h1 : ‖(actualBorelEdges hη hφ).2.1‖ ≤ E := by
    apply bnc0905_borel_norm _ hE
    intro p
    simpa only [actualBorelEdges,closedBorelEdgeField,closedEdgeField,characteristicPoint,transportJets,wordPartial,ite_true,add_zero] using hOut p.val.1 p.property.1.1 [true,true,false] (by decide)
  have h0 : ‖(actualBorelEdges hη hφ).2.2‖ ≤ E := by
    apply bnc0905_borel_norm _ hE
    intro p
    simpa only [actualBorelEdges,closedBorelEdgeField,closedEdgeField,characteristicPoint,transportJets,wordPartial,ite_true,add_zero] using hOut p.val.1 p.property.1.1 [true,true,true] (by decide)
  exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h2,h3⟩,norm_prod_le_iff.mpr ⟨h1,h0⟩⟩

/-- Graph node BNC09-05: the actual four-row forcing
is controlled entirely by the prescribed edge jets and lower interior jets. -/
theorem bnc0905_actual_forcing_bound {c η m M B E : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η)) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hR : ∀ p ∈ bncQuadrant c η, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial (bncQuadrant c η) w r p| ≤ B)
    (hF : ∀ p ∈ bncQuadrant c η, ∀ w : List Bool, w.length ≤ 2 →
      |wordPartial (bncQuadrant c η) w φ p| ≤ B)
    (hOut : ∀ u ∈ Icc (c-η) c, ∀ w : List Bool, w.length ≤ 3 →
      |wordPartial (bncQuadrant c η) w φ (u,c)| ≤ E)
    (hIn : ∀ v ∈ Icc c (c+η),
      |partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
        (partialV (bncQuadrant c η) φ)) (c,v)| ≤ E) :
    ‖actualBorelCornerForcing hη g hφ‖ ≤ E+(M/m)*(1/m)*(8*B^2) := by
  obtain ⟨h02,h11,h20⟩ := bnc0905_actual_sources_norm hη g.regular hφ hB hR hF
  exact bnc0905_forcing_bound hη g _ _ _ _
    (bnc0905_actual_edges_norm hη hφ hE hOut hIn) h02 h11 h20

end CriticalCollapse.B05274
