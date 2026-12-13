module

public import CriticalCollapse.Proofs.B03265.CornerWidth

@[expose] public section
namespace CriticalCollapse.B03265
open Set Bnc04b Bnc04c Bnc04d Defs146 Axc2b167

/-- Graph node BNC09-03, uniform bootstrap geometry: choose the width before the solution. Every normalized
radius with C³ size at most 4K then has the corrected order-one slope
window and the actual AXC2b half-norm bound on every smaller quadrant. -/
theorem bnc0903_uniform_geometry (K H : ℝ) (hK : 0 ≤ K) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧ ∀ η : ℝ, ∀ hη : 0 < η, η ≤ δ →
      ∀ (c : ℝ) (r : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 3 r (bncQuadrant c H) → r (c,c)=0 →
      partialU (bncQuadrant c H) r (c,c)=-(1/2:ℝ) →
      partialV (bncQuadrant c H) r (c,c)=(1/2:ℝ) →
      Inv.fieldCkNorm 3 (bncQuadrant c H) r ≤ 4*K →
      let N := Inv.fieldCkNorm 3 (bncQuadrant c H) r
      ∃ g : CornerGeometry c η r ((1/2)*(1-4*N*η)) ((1/2)*(1+4*N*η)),
        (973/2000:ℝ) ≤ (1/2)*(1-4*N*η) ∧
        (1/2)*(1+4*N*η) ≤ (1027/2000:ℝ) ∧
        ((1/2)*(1+4*N*η))/((1/2)*(1-4*N*η)) ≤ 2 ∧
        ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num)
          (show (0:ℝ)≤1 by norm_num)).comp
            (geometricRow hη g false (show (0:ℝ)<1 by norm_num)
              (show (0:ℝ)≤3 by norm_num))‖ ≤ (1/2:ℝ) := by
  obtain ⟨w,hw,hwN⟩ := bnc0903_uniformTransportWidth K hK
  refine ⟨min H w,lt_min hH hw,min_le_left _ _,?_⟩
  intro η hη hηδ c r hr hr0 hU hV hNK N
  have hN : 0 ≤ N := Inv.fieldCkNorm_nonneg _ _ _
  have hwN' := hwN N hN hNK
  have hηw : η ≤ w := hηδ.trans (min_le_right _ _)
  have hsmall : 4*N*η ≤ 27/1000 :=
    (mul_le_mul_of_nonneg_left hηw (by positivity : 0 ≤ 4*N)).trans hwN'.1
  obtain ⟨_,_,hloc⟩ := gtCtAxc2b_normalized_c3Norm_cutoff hH hr hr0 hU hV
  have hηcut : η ≤ min H (axc2bEta2 (1/2) (2*N)) :=
    le_min (hηδ.trans (min_le_left _ _)) (hηw.trans hwN'.2)
  obtain ⟨g,_,hloop⟩ := hloc η hη hηcut
  refine ⟨g,by nlinarith,by nlinarith,?_,hloop.le⟩
  apply (div_le_iff₀ g.lower_pos).2
  nlinarith

end CriticalCollapse.B03265
