module

public import CriticalCollapse.Proofs.Axc2b167.Localization

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b, centre-normalised specialization
(GT-CENTRE-THEOREM L.91,L.806; BNC09 L.80): when the source gauge fixes
the corner slopes to one half, the printed perturbation constant depends
only on the original C3 norm, with explicit coefficient 208N. This is a
specialization, not a claim that an arbitrary positive corner slope is fixed. -/
theorem gtCtAxc2b_normalized_c3Norm_cutoff {uEdge H : ℝ} (hH : 0 < H)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hr0 : r (uEdge,uEdge)=0)
    (hU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -(1/2:ℝ))
    (hV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = (1/2:ℝ)) :
    let N := Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
    let δ := min H (axc2bEta2 (1/2) (2*N))
    0 < δ ∧ δ ≤ H ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ δ →
      ∃ g : CornerGeometry uEdge η r ((1/2)*(1-4*N*η)) ((1/2)*(1+4*N*η)),
        ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
          (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ ≤
          Ready141.gtCtAxc2bFlatFactor*(1+(208*N)*η) ∧
        ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
          (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ < 1/2 := by
  have hh := gtCtAxc2b_c3Norm_cutoff hH (by norm_num : (0:ℝ)<1/2) hr hr0 hU hV
  dsimp only at hh ⊢
  have hscale (x y : ℝ) : 2*x*y/(1/2)=4*x*y := by ring
  have hcoef (x : ℝ) : 104*x/(1/2)=208*x := by ring
  simpa only [hscale,hcoef] using hh

end CriticalCollapse.Axc2b167
