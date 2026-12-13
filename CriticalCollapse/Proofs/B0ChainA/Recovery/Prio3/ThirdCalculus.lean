module

public import CriticalCollapse.Proofs.RiiOwnerB.ScalarSecondGarfDifference
public import CriticalCollapse.Proofs.RiiOwnerC.ChartHigherPartials

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set DoubleNull GarfExact

/-- Source calculus for P:main-proposition-region-ii#dV3-phi (L.1785):
restricting the source domain preserves the third outgoing derivative. -/
theorem outgoing_third_subset {D S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hF : ContDiffOn ℝ 3 F D) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialV S (partialV S (partialV S F)) p =
      partialV D (partialV D (partialV D F)) p := by
  have heq : EqOn (partialV S (partialV S F)) (partialV D (partialV D F)) S :=
    fun q hq => RiiOwnerB.outgoing_second_subset hD hS hSD (hF.of_le (by norm_num)) hq
  rw [partialV_congr heq hp]
  exact Model2.partialV_subset hSD hS hp
    ((contDiffOn_partialV (n:=1) (contDiffOn_partialV (n:=2) hF hD) hD).differentiableOn (by norm_num) _ (hSD hp))

/-- Source calculus for P:main-proposition-region-ii#dV3-phi (L.1785):
the Region I scalar error is the actual third partial minus the Garfinkle
third jet, including the one-sided derivative at the matching curve. -/
theorem scalarThird_garf_difference {D : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0) (hΦ : ContDiffOn ℝ 3 Φ D)
    (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (partialV D (fun q => Φ q-garfinklePhi c q))) p =
      partialV D (partialV D (partialV D Φ)) p-phiVVV c p := by
  have heq : EqOn (partialV D (partialV D (fun q => Φ q-garfinklePhi c q)))
      (fun q => partialV D (partialV D Φ) q-phiVV c q) D :=
    fun q hq => RiiOwnerB.scalarSecond_garf_difference hD hD0 (hΦ.of_le (by norm_num)) c hq
  rw [partialV_congr heq hp,
    partialV_sub (hD p hp)
      ((contDiffOn_partialV (n:=1) (contDiffOn_partialV (n:=2) hΦ hD) hD).differentiableOn (by norm_num) p hp)
      (garfExact_phiVV_jet c (hD0 hp)).differentiableAt.differentiableWithinAt,
    partialV_eq_of_hasFDerivWithinAt (garfExact_phiVV_jet c (hD0 hp)).hasFDerivWithinAt (hD p hp)]
  simp

end CriticalCollapse.B0ChainARecovery.Prio3
