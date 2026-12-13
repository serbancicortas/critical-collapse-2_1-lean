module

public import CriticalCollapse.Proofs.B03265.CornerUniformGeometry
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section
namespace CriticalCollapse.B05274
open Set Bnc04b Bnc04c Bnc04d B03265

/-- Graph node BNC09-05: the geometric cutoff is chosen
from the lower radius bound before the solution, and supplies the fixed
source theta0=0.027 slope window on every smaller closed quadrant. -/
theorem bnc0905_uniform_geometry (B H : ℝ) (hB : 0 ≤ B) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ H ∧ ∀ η : ℝ, 0 < η → η ≤ δ →
      ∀ (c : ℝ) (r : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 3 r (bncQuadrant c H) → r (c,c)=0 →
      partialU (bncQuadrant c H) r (c,c)=-(1/2:ℝ) →
      partialV (bncQuadrant c H) r (c,c)=(1/2:ℝ) →
      Inv.fieldCkNorm 3 (bncQuadrant c H) r ≤ B →
      CornerGeometry c η r ((1-(27/1000:ℝ))/2) ((1+(27/1000:ℝ))/2) := by
  obtain ⟨δ,hδ,hδH,hgeom⟩ := bnc0903_uniform_geometry B H hB hH
  refine ⟨δ,hδ,hδH,?_⟩
  intro η hη hηδ c r hr hr0 hU hV hN
  obtain ⟨g,hlo,hhi,_,_⟩ := hgeom η hη hηδ c r hr hr0 hU hV (hN.trans (by linarith))
  refine ⟨g.regular,g.corner,by norm_num,?_⟩
  intro p hp
  obtain ⟨a,b,d,e⟩ := g.slopes p hp
  constructor
  · linarith
  · constructor
    · linarith
    · constructor <;> linarith

/-- Graph node BNC09-05: the selected numerical
window satisfies precisely the source two-step smallness condition. -/
theorem bnc0905_theta0 : (0:ℝ) ≤ 27/1000 ∧ (27/1000:ℝ) < 1/2 ∧
    (0.40:ℝ)*((1+27/1000)/(1-27/1000))^4 ≤ 1/2 := by norm_num

/-- Graph node BNC09-05: closed quadrant calculus
has unique within-domain derivatives and approaches every edge from its interior. -/
theorem bnc0905_closed_calculus (c : ℝ) {η : ℝ} (hη : 0 < η) :
    UniqueDiffOn ℝ (bncQuadrant c η) ∧
      bncQuadrant c η ⊆ closure (interior (bncQuadrant c η)) := by
  obtain ⟨_,_,_,_,hI,hJ⟩ := bnc0904_punctured_patches (uEdge := c) hη
  exact Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc hI hJ

end CriticalCollapse.B05274
