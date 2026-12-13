module

public import CriticalCollapse.Proofs.Defs146.Axc2bMixedBound

@[expose] public section

namespace CriticalCollapse.Defs146

open Set AxcLip AxcEU AxcK3Verified Bnc04b Bnc04c

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.760–763,L.806):
the actual mixed source of the landed C1 solution belongs to the bounded
source carrier in the original u,v coordinates and is continuous off c.
Both conclusions are derived from compatible C2 edge regularity, rather
than included as second-derivative hypotheses. -/
theorem gtCtAxc2b_firstStep_mixed_field
    {e : Edges} {uEdge η ηe a E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a a E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀+G)*η ≤ (1/50)*a)
    (Q : Field η) (hIF : IsIFSystem e ηe Λ U Q)
    (hc : a*e.q₂ 0=a*e.p₁ 0)
    (hP : ContDiffOn ℝ 1 e.p₁ (Icc 0 η)) (hQ : ContDiffOn ℝ 1 e.q₂ (Icc 0 η)) :
    ∃ F : QuadrantFields uEdge η, Continuous (fun p => F p) ∧
      ∀ p : bncPuncturedQuadrant uEdge η,
        F p = scalarCrossSource η (reconstructedR e U)
          (cornerExtension U.p (e.p₁ 0)) (cornerExtension Q (e.q₂ 0)) (axc2bFromNull uEdge p) := by
  obtain ⟨B,hB,hbound⟩ := gtCtAxc2b_mixed_quotient_bounded he hη hηe U hU hgeo Q hIF hc hP hQ
  have hgeo' : (E₀+G)*η ≤ (1/50)*min a a := by simpa only [min_self] using hgeo
  have hm (p : bncPuncturedQuadrant uEdge η) :
      axc2bFromNull uEdge p ∈ quadrant η \ {(0,0)} := by
    apply (gtCtAxc2b_toNull_punctured (uEdge := uEdge)).mp
    simpa only [gtCtAxc2b_coordinates_inverse] using p.property
  let raw := fun p : bncPuncturedQuadrant uEdge η =>
    scalarCrossSource η (reconstructedR e U)
      (cornerExtension U.p (e.p₁ 0)) (cornerExtension Q (e.q₂ 0)) (axc2bFromNull uEdge p)
  have hb : ∀ p, |raw p| ≤ B := by
    intro p
    let z : Domain η := ⟨axc2bFromNull uEdge p,hm p⟩
    have hz := hbound z
    have hp := cornerExtension_apply U.p (e.p₁ 0) z
    have hq := cornerExtension_apply Q (e.q₂ 0) z
    dsimp only [raw,scalarCrossSource]
    change |(radiusB η (reconstructedR e U) z.val * cornerExtension Q (e.q₂ 0) z.val -
      radiusA η (reconstructedR e U) z.val * cornerExtension U.p (e.p₁ 0) z.val) /
      (2*reconstructedR e U z.val)| ≤ B
    rw [hp,hq]
    exact hz
  let F : QuadrantFields uEdge η := ⟨raw,(bnc0904_boundedFields_iff _).mpr ⟨B,hb⟩⟩
  have hmap : Continuous (fun p : bncPuncturedQuadrant uEdge η => axc2bFromNull uEdge p) := by
    unfold axc2bFromNull
    fun_prop
  have hcont := (ifSystem_crossSource_continuous he hη hηe U hU hgeo' Q hIF hc).comp_continuous hmap hm
  exact ⟨F,hcont,fun _ => rfl⟩

end CriticalCollapse.Defs146
