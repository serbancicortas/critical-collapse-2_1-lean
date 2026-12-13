module

public import CriticalCollapse.Proofs.Ria279.C2Parent
public import CriticalCollapse.Proofs.GarfEight.Bounds
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingSecondChart

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull GarfExact

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
the actual RI scalar-error second derivative is the physical second
partial minus the exact Garfinkle jet, on the same frozen carrier. -/
theorem scalarSecond_garf_difference {D : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0) (hΦ : ContDiffOn ℝ 2 Φ D)
    (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => Φ q-garfinklePhi c q)) p =
      partialV D (partialV D Φ) p-phiVV c p := by
  have hf : EqOn (fun q => Φ q-garfinklePhi c q) (fun q => Φ q-phi c q) D := by
    intro q hq
    dsimp only
    rw [GarfProv.phi_eq c (hD0 hq)]
  have heV : EqOn (partialV D (fun q => Φ q-garfinklePhi c q))
      (fun q => partialV D Φ q-phiV c q) D := by
    intro q hq
    rw [partialV_congr hf hq,
      partialV_sub (hD q hq) (hΦ.differentiableOn (by norm_num) q hq)
        (garfExact_phi_jet c (hD0 hq)).differentiableAt.differentiableWithinAt,
      partialV_eq_of_hasFDerivWithinAt (garfExact_phi_jet c (hD0 hq)).hasFDerivWithinAt (hD q hq)]
    simp
  rw [partialV_congr heV hp,
    partialV_sub (hD p hp) (differentiableWithinAt_partialV hΦ hD hp)
      (garfExact_phiV_jet c (hD0 hp)).differentiableAt.differentiableWithinAt,
    partialV_eq_of_hasFDerivWithinAt (garfExact_phiV_jet c (hD0 hp)).hasFDerivWithinAt (hD p hp)]
  simp

end CriticalCollapse.RiiOwnerB
