module

public import CriticalCollapse.Proofs.Axc2b167.Vertex
public import CriticalCollapse.Proofs.AxcEU.ScalarEdges

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set AxcLip AxcEU AxcK3Verified Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.760–763,L.806):
the actual scalar first-derivative identifications from the C1 step and its
original C2 edge profiles produce a bounded actual mixed field. Neither a
bounded second scalar jet nor a corner limit for it is a premise. -/
theorem gtCtAxc2b_original_mixed_field
    {e : Edges} {uEdge η ηe a E₀ PiBound G Λ m M : ℝ}
    (he : HasEdgeData e ηe a a E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀+G)*η ≤ (1/50)*a)
    (Q : Field η) (hIF : IsIFSystem e ηe Λ U Q)
    (hc : a*e.q₂ 0=a*e.p₁ 0)
    (hP : ContDiffOn ℝ 1 e.p₁ (Icc 0 η)) (hQ : ContDiffOn ℝ 1 e.q₂ (Icc 0 η))
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hm : a/2 ≤ m) (hM : M ≤ 2*a)
    (hrU : partialU (bncQuadrant uEdge η) r (uEdge,uEdge) = -a)
    (hrV : partialV (bncQuadrant uEdge η) r (uEdge,uEdge) = a)
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hPid : ∀ p : bncPuncturedQuadrant uEdge η,
      partialU (bncPuncturedQuadrant uEdge η) φ p =
        cornerExtension U.p (e.p₁ 0) (axc2bFromNull uEdge p))
    (hQid : ∀ p : bncPuncturedQuadrant uEdge η,
      partialV (bncPuncturedQuadrant uEdge η) φ p =
        cornerExtension Q (e.q₂ 0) (axc2bFromNull uEdge p))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) :
    ∃ M0 : QuadrantFields uEdge η, Continuous (fun p => M0 p) ∧
      ∀ p : bncPuncturedQuadrant uEdge η,
        M0 p = partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p := by
  obtain ⟨C,hC,hvertex⟩ := gtCtAxc2b_c1_vertex_lipschitz he hη hηe U hU hgeo Q hIF hc hP hQ
  apply gtCtAxc2b_mixed_field_of_vertex_bounds hη he.a_pos hC g hm hM hrU hrV hφ hc
    (hWave := hWave)
  intro p
  have hp : axc2bFromNull uEdge p ∈ quadrant η \ {(0,0)} := by
    apply (gtCtAxc2b_toNull_punctured (uEdge := uEdge)).mp
    rw [gtCtAxc2b_coordinates_inverse]
    exact p.property
  let z : Domain η := ⟨axc2bFromNull uEdge p,hp⟩
  have hh := hvertex z
  rw [hPid p,hQid p,show axc2bFromNull uEdge p=z.val from rfl,
    cornerExtension_apply U.p (e.p₁ 0) z,cornerExtension_apply Q (e.q₂ 0) z]
  exact hh

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.760,L.781,L.794):
the original IF edge values and C1 scalar identifications supply the exact
first-trace identities needed to identify the tangential second edge jets. -/
theorem gtCtAxc2b_original_first_edge_traces
    {e : Edges} {uEdge η ηe a E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a a E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (Q : Field η) (hIF : IsIFSystem e ηe Λ U Q)
    {φ : ℝ × ℝ → ℝ}
    (hPid : ∀ p : bncPuncturedQuadrant uEdge η,
      partialU (bncPuncturedQuadrant uEdge η) φ p =
        cornerExtension U.p (e.p₁ 0) (axc2bFromNull uEdge p))
    (hQid : ∀ p : bncPuncturedQuadrant uEdge η,
      partialV (bncPuncturedQuadrant uEdge η) φ p =
        cornerExtension Q (e.q₂ 0) (axc2bFromNull uEdge p)) :
    (∀ t ∈ Ioc 0 η, e.p₁ t = partialU (bncPuncturedQuadrant uEdge η) φ (uEdge-t,uEdge)) ∧
    (∀ t ∈ Ioc 0 η, e.q₂ t = partialV (bncPuncturedQuadrant uEdge η) φ (uEdge,uEdge+t)) := by
  constructor
  · intro t ht
    have hp : (uEdge-t,uEdge) ∈ bncPuncturedQuadrant uEdge η := by
      refine ⟨⟨⟨by linarith [ht.2],by linarith [ht.1]⟩,⟨le_rfl,by linarith⟩⟩,?_⟩
      intro hh
      have hx := congrArg Prod.fst hh
      change uEdge-t=uEdge at hx
      linarith [ht.1]
    rw [hPid ⟨_,hp⟩]
    simpa only [axc2bFromNull,sub_sub_cancel,sub_self] using
      (ifSystem_P_edge he hη hηe U Q hIF (Ioc_subset_Icc_self ht)).symm
  · intro t ht
    have hp : (uEdge,uEdge+t) ∈ bncPuncturedQuadrant uEdge η := by
      refine ⟨⟨⟨by linarith,le_rfl⟩,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩,?_⟩
      intro hh
      have hy := congrArg Prod.snd hh
      change uEdge+t=uEdge at hy
      linarith [ht.1]
    rw [hQid ⟨_,hp⟩]
    simpa only [axc2bFromNull,add_sub_cancel_left,sub_self] using
      (ifSystem_Q_edge he hη hηe U Q hIF (Ioc_subset_Icc_self ht)).symm

end CriticalCollapse.Axc2b167
