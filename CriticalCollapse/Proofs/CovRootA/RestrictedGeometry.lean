module

public import CriticalCollapse.Proofs.XiOde.ApproxXiOde
public import CriticalCollapse.Proofs.Mono.CovReg
public import CriticalCollapse.Proofs.CovRootA.Chart

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0

/-- Graph node COV-RESTRICT-DERIVED, geometry for
the SOL clause: the restricted background domain has unique derivatives, including
the initial centre corner. Closed curved strips contained in the domain supply
the derivatives at every point. -/
theorem uniqueDiffOn_b0P {n : ℕ} (hn : 4 ≤ n) {uIn V0 : ℝ} (hV0 : 0 < V0) :
    UniqueDiffOn ℝ (b0P n uIn V0) := by
  intro p hp
  let b := p.1 / 2
  have hpb : p.1 < b := by dsimp [b]; linarith [hp.2.1]
  have hb : b < 0 := by dsimp [b]; linarith [hp.2.1]
  have hwidth : ∀ t ∈ Icc uIn b, b0VGamma n t < V0 := by
    intro t ht
    exact (b0Vchart_neg (n := n) (ht.2.trans_lt hb)).trans hV0
  have hder : ∀ t ∈ Icc uIn b,
      HasDerivWithinAt (b0VGamma n) (deriv (b0VGamma n) t) (Icc uIn b) t := by
    intro t ht
    exact (centreChartJacobian hn (ht.2.trans_lt hb)).2.1.hasDerivWithinAt
  have hstrip := XiOde.uniqueDiffOn_curvedStrip (hp.1.trans_lt hpb) hwidth hder
  have hpstrip : p ∈ XiOde.curvedStrip uIn b V0 (b0VGamma n) :=
    ⟨⟨hp.1, hpb.le⟩, hp.2.2⟩
  apply (hstrip p hpstrip).mono
  intro q hq
  exact ⟨hq.1.1, hq.1.2.trans_lt hb, hq.2⟩

end CriticalCollapse.CovRootA
