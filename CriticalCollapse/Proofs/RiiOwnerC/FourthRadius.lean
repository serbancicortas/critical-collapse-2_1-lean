module

public import CriticalCollapse.Proofs.RiiOwnerC.RadiusIdentities
public import CriticalCollapse.Proofs.RiiOwnerC.ProductJets

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set DoubleNull

/-- Analytic helper for #dV4-r (arXiv v1 L.1874–1877): twice differentiate
Raychaudhuri and obtain the complete seven-term fourth derivative formula.
The source C3 solution class suffices; no fourth scalar/lapse derivative
or additional differentiated equation is assumed. -/
theorem radius_vvvv {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    let l := fun q => Real.log (Ω2 q)
    partialV D (partialV D (partialV D (partialV D r))) p =
      partialV D (partialV D (partialV D l)) p * partialV D r p +
      2 * partialV D (partialV D l) p * partialV D (partialV D r) p +
      partialV D l p * partialV D (partialV D (partialV D r)) p -
      partialV D (partialV D r) p * (partialV D φ p) ^ 2 -
      4 * partialV D r p * partialV D φ p * partialV D (partialV D φ) p -
      2 * r p * (partialV D (partialV D φ) p) ^ 2 -
      2 * r p * partialV D φ p * partialV D (partialV D (partialV D φ)) p := by
  let l := fun q => Real.log (Ω2 q)
  have hl : ContDiffOn ℝ 3 l D :=
    h.2.2.1.log (fun q hq => (h.2.2.2.2.2.1 q hq).ne')
  have hr3 : ContDiffOn ℝ 3 r D := h.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr3 h.2.1
  have hlv : ContDiffOn ℝ 2 (partialV D l) D := contDiffOn_partialV hl h.2.1
  have hpv : ContDiffOn ℝ 2 (partialV D φ) D := contDiffOn_partialV h.2.2.2.2.1 h.2.1
  have he : EqOn (partialV D (partialV D r))
      (fun q => partialV D l q * partialV D r q - r q * (partialV D φ q) ^ 2) D :=
    fun q hq => (GtMisc.gt22_pureRadius_equations h hq).2
  have heV : EqOn (partialV D (partialV D (partialV D r)))
      (partialV D (fun q => partialV D l q * partialV D r q - r q * (partialV D φ q) ^ 2)) D :=
    fun q hq => partialV_congr he hq
  dsimp only
  rw [partialV_congr heV hp,
    partialV2_sub h.2.1 (f := fun q => partialV D l q * partialV D r q)
      (g := fun q => r q * (partialV D φ q) ^ 2) (hlv.mul hrv) (hr2.mul (hpv.pow 2)) hp,
    partialV2_mul h.2.1 hlv hrv hp,
    partialV2_mul h.2.1 (g := fun q => (partialV D φ q) ^ 2) hr2 (hpv.pow 2) hp,
    partialV_sq (h.2.1 p hp) (hpv.differentiableOn (by norm_num) p hp),
    partialV2_sq h.2.1 hpv hp]
  ring

end CriticalCollapse.RiiOwnerC
