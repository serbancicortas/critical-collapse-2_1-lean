module

public import CriticalCollapse.Proofs.Axc2b167.Normalized
public import CriticalCollapse.Proofs.Elem.LoopBanach

@[expose] public section
namespace CriticalCollapse.B03265
open Set Bnc04b Bnc04c Bnc04d Defs146 Axc2b167

/-- Graph node BNC09-03, order-two transport step (GT-CT-AXC2b): the actual two-row geometric operator of a
normalised C³ radius has a uniformly bounded inverse on every width
below the source cutoff. -/
theorem bnc0903_actual_orderTwo_inverse {uEdge H : ℝ} (hH : 0 < H)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hr0 : r (uEdge,uEdge)=0)
    (hU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -(1/2:ℝ))
    (hV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = (1/2:ℝ)) :
    let N := Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
    let δ := min H (axc2bEta2 (1/2) (2*N))
    0 < δ ∧ δ ≤ H ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ δ →
      ∃ g : CornerGeometry uEdge η r ((1/2)*(1-4*N*η)) ((1/2)*(1+4*N*η)),
        let A := (geometricRow hη g true (show (0:ℝ)<3 by norm_num)
          (show (0:ℝ)≤1 by norm_num)).comp
            (geometricRow hη g false (show (0:ℝ)<1 by norm_num)
              (show (0:ℝ)≤3 by norm_num))
        IsUnit (1-A) ∧ ‖Ring.inverse (1-A)‖ ≤ 2 := by
  dsimp only
  obtain ⟨hδ,hδH,h⟩ := gtCtAxc2b_normalized_c3Norm_cutoff hH hr hr0 hU hV
  refine ⟨hδ,hδH,?_⟩
  intro η hη hηδ
  obtain ⟨g,_,hhalf⟩ := h η hη hηδ
  let A := (geometricRow hη g true (show (0:ℝ)<3 by norm_num)
    (show (0:ℝ)≤1 by norm_num)).comp
      (geometricRow hη g false (show (0:ℝ)<1 by norm_num)
        (show (0:ℝ)≤3 by norm_num))
  have hm : ‖A^1‖ ≤ (1/2:ℝ) := by simpa only [pow_one] using hhalf.le
  obtain ⟨hu,hn⟩ := Elem.bnc09_04_loopBanach A ‖A‖ (1/2) 1 le_rfl hm (by norm_num)
  refine ⟨g,hu,?_⟩
  change ‖Ring.inverse (1-A)‖ ≤ 2
  convert hn using 1
  norm_num [Finset.sum_range_succ]

/-- Graph node BNC09-03, uniform order-two cutoff: under the continuity bootstrap `N≤4K₁`, the
AXC2b radius-dependent threshold is bounded below by the single
width chosen from `K₁`. -/
theorem bnc0903_orderTwo_uniformCutoff {K N η : ℝ}
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hNK : N ≤ 4*K)
    (hη : η ≤ axc2bEta2 (1/2) (8*K)) :
    η ≤ axc2bEta2 (1/2) (2*N) := by
  unfold axc2bEta2 at hη ⊢
  have hdN : 0 < 104*(2*N+1) := by positivity
  have hdK : 0 < 104*(8*K+1) := by positivity
  have hle : (1/2:ℝ)/(104*(8*K+1)) ≤ (1/2:ℝ)/(104*(2*N+1)) := by
    apply (div_le_div_iff₀ hdK hdN).2
    nlinarith
  exact hη.trans hle

end CriticalCollapse.B03265
