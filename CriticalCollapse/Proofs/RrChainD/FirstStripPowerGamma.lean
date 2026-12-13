module

public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set EpsChainB DoubleNull

/-- RR-64-B §3.5 (B1-A3 and B1-C0). Gamma of the raw power image
is the physical Gamma of the same development. The physical partial
may be taken on the larger development, even at a closed strip edge. -/
theorem rr64b1_powerGamma {b : ℝ} {D S : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hb : 0 < b) (hNeg : ∀ p ∈ S, p.2 < 0) (hSub : S ⊆ D)
    (hS : UniqueDiffOn ℝ S) (hr : DifferentiableOn ℝ r D) :
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let P := F '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    ∀ q ∈ P, O q/partialV P (r ∘ w) q = Ω (w q)/partialV D r (w q) := by
  intro F P w O q hq
  obtain ⟨p,hp,rfl⟩ := hq
  have hNegp := hNeg p hp
  have hw : w (F p) = p := Prod.ext rfl (negativePowerChart_inverse hb.ne' hNegp)
  have hDp := hr p (hSub hp)
  have hJet := (negativePowerChart_partials hb hNeg hS hp (hDp.mono hSub)).2
  change partialV P (r ∘ w) (F p) = _ at hJet
  rw [Model2.partialV_subset hSub hS hp hDp] at hJet
  change Ω (w (F p))/(b*(-(w (F p)).2)^(b-1))/partialV P (r ∘ w) (F p) = _
  rw [hw,hJet,show Ω p/(b*(-p.2)^(b-1)) = (b*(-p.2)^(b-1))⁻¹*Ω p by
    rw [div_eq_mul_inv,mul_comm]]
  exact mul_div_mul_left _ _ (inv_ne_zero (mul_pos hb (Real.rpow_pos_of_pos (neg_pos.mpr hNegp) _)).ne')

end CriticalCollapse.RrChainD
