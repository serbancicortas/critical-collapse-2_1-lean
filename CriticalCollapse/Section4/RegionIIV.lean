module

public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.CoordV

@[expose] public section

namespace CriticalCollapse

/-- The region near the cone `ℛ^II` written in the coordinates `(u, V)` of Proposition 4.1
(paper L.1242, L.1494): the image of `ℛ^II = regionII c Λ u_in` under the chart
`(u, v) ↦ (u, V(v))`, `V(v) = -|v|^{1/(2n)}`. -/
noncomputable def regionIIV (n : ℕ) (c Λ uIn : ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' regionII c Λ uIn

end CriticalCollapse
