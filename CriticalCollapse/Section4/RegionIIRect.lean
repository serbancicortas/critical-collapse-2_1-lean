module

public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve

@[expose] public section

namespace CriticalCollapse

/-- The integration domain `ℛ^II_{u,V}` of Proposition 4.2 (paper L.1494), for a point `(u, V)`
of `ℛ^II` in the `(u, V)` chart:
`ℛ^II_{u,V} = {(u', V') ∈ ℛ^II : u ≤ u' ≤ u_𝒞(V), V_𝒞(u') ≤ V' ≤ V}`, where
`V_𝒞(u') = V(v_𝒞(u'))` and `u_𝒞(V) = u_𝒞(v(V))` (paper L.1418), with `v(V) = -|V|^{2n}` the
inverse of `V(v) = -|v|^{1/(2n)}` on `v ≤ 0`. -/
noncomputable def regionIIRect (n : ℕ) (c Λ uIn u V : ℝ) : Set (ℝ × ℝ) :=
  {q | q ∈ regionIIV n c Λ uIn ∧ u ≤ q.1 ∧ q.1 ≤ uCurve c Λ (-|V| ^ (2 * n)) ∧
    coordV n (vCurve c Λ q.1) ≤ q.2 ∧ q.2 ≤ V}

end CriticalCollapse
