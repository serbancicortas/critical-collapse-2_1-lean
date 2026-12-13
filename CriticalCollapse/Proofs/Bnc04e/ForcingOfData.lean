module

public import CriticalCollapse.Proofs.Bnc04e.Forcing
public import CriticalCollapse.Proofs.Bnc04e.BorelMaps

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Bnc04b Bnc04d

/-- Bounded Borel forcing from the four independently prescribed edge
jets on their actual one-dimensional domains [0,eta] and three bounded
Borel sources on D;, as amended by.
The codomain certifies both boundedness and Borel preservation. -/
noncomputable def borelForcingOfData {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (e2 e3 e1 e0 : BorelFields (Icc (0:ℝ) η))
    (L02 L11 L20 : QuadrantBorel uEdge η) :
    (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η) :=
  borelCornerForcing hη g
    ((borelEdgeProfile true e2,borelEdgeProfile false e3),
      (borelEdgeProfile true e1,borelEdgeProfile true e0)) L02 L11 L20

end CriticalCollapse.Bnc04e
