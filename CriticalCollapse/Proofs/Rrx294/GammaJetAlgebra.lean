module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Rrx294

/-- Graph node RR-63-E: the exact first
jet difference identity for the actual positive gamma fields. -/
theorem rr63e_firstJetIdentity {g gE g1 gE1 : ℝ} (hg : g ≠ 0) (hgE : gE ≠ 0) :
    gE1-g1 = (gE-g)*(gE1/gE) + g*(gE1/gE-g1/g) := by
  field_simp
  ring

/-- Graph nodes RR-63-E / RR-63-DC2-E2:
the exact second gamma-jet expansion contains the background second
logarithmic derivative, the logarithmic difference jets, and the square term.
All terms are retained. -/
theorem rr63e_secondJetIdentity {g gE g1 gE1 g2 gE2 : ℝ}
    (hg : g ≠ 0) (hgE : gE ≠ 0) :
    gE2-g2 =
      (gE-g) * ((g1/g)^2 + (g2*g-g1^2)/g^2) +
      2*gE*(g1/g)*(gE1/gE-g1/g) +
      gE*((gE1/gE-g1/g)^2 + (gE2*gE-gE1^2)/gE^2 - (g2*g-g1^2)/g^2) := by
  field_simp
  ring

/-- Graph node RM61: exact telescope of the
chart-invariant gamma derivative formula, including the scalar scaling term
minus epsilon(2-epsilon). -/
theorem rm61_gammaDerivativeIdentity {G GE R RE P PE D DE eps : ℝ}
    (hD : D ≠ 0) (hDE : DE ≠ 0) :
    GE*RE*PE^2/DE - G*R*P^2/D =
      (GE-G)*RE*PE^2/DE + G*(RE-R)*PE^2/DE +
      G*R*(PE-(1-eps)*P)*(PE+(1-eps)*P)/DE +
      G*R*((1-eps)*P)^2*(D-DE)/(DE*D) -
      eps*(2-eps)*G*R*P^2/D := by
  field_simp
  ring

/-- Graph node R63B-4 ( Table T2-L2, L.90-L.126;
RR-F1 signed form): the source second-lapse shift keeps its exact sign. -/
theorem r63b4_secondLapseShift {eps Λ L LE h2 : ℝ}
    (hscale : LE = (1-eps)^2 * L + h2) :
    LE + Λ/2 = (1-eps)^2 * (L+Λ/2) + h2 + eps*(2-eps)*Λ/2 := by
  rw [hscale]
  ring

end CriticalCollapse.Rrx294
