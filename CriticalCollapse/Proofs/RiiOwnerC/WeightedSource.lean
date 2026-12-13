module

public import CriticalCollapse.Proofs.RiiOwnerC.WeightedJets

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set DoubleNull

/-- Analytic helper for RII-D3PHI (RII-MAIN-GAPS §7.4): instantiate
all six differentiated integrand groups with the actual radius and scalar
within-domain jets. The lower radius bound is used only to differentiate
the literal positive-radius weight. No integral bound is assumed. -/
theorem riiD3Phi_integrand {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hpos : ∀ q ∈ D, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q =>
      ((1 / 2 : ℝ) * (r q) ^ (-1 / 2 : ℝ)) * partialV D r q * partialU D φ q)) p =
      ((3 / 8 : ℝ) * (r p) ^ (-5 / 2 : ℝ) * (partialV D r p) ^ 2 -
        (1 / 4 : ℝ) * (r p) ^ (-3 / 2 : ℝ) * partialV D (partialV D r) p) *
        partialV D r p * partialU D φ p -
      (1 / 2 : ℝ) * (r p) ^ (-3 / 2 : ℝ) * partialV D r p *
        (partialV D (partialV D r) p * partialU D φ p +
          partialV D r p * partialV D (partialU D φ) p) +
      ((1 / 2 : ℝ) * (r p) ^ (-1 / 2 : ℝ)) *
        (partialV D (partialV D (partialV D r)) p * partialU D φ p +
          2 * partialV D (partialV D r) p * partialV D (partialU D φ) p +
          partialV D r p * partialV D (partialV D (partialU D φ)) p) := by
  have hr3 : ContDiffOn ℝ 3 r D := h.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hpow : ContDiffOn ℝ 2 (fun q => (r q) ^ (-1 / 2 : ℝ)) D :=
    hr2.rpow_const_of_ne (fun q hq => (hpos q hq).ne')
  have hw : ContDiffOn ℝ 2 (fun q => (1 / 2 : ℝ) * (r q) ^ (-1 / 2 : ℝ)) D :=
    contDiffOn_const.mul hpow
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr3 h.2.1
  have hpu : ContDiffOn ℝ 2 (partialU D φ) D := contDiffOn_partialU h.2.2.2.2.1 h.2.1
  have he := partialV2_triple h.2.1 hw hrv hpu hp
  rw [(weightedCoefficient_jets h.2.1 hr2 hpos hp).1,
    (weightedCoefficient_jets h.2.1 hr2 hpos hp).2] at he
  rw [he]
  ring

end CriticalCollapse.RiiOwnerC
