module

public import CriticalCollapse.Proofs.RiEps.GammaBarActual

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIE-BCU: the two remaining positive-order incoming gammabar
representatives are the third and fourth radius derivatives, with
the mixed derivative taken in the order provided by HU. -/
theorem gammaBar_higherIncoming_jets {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 4 r D) {p : ℝ × ℝ} (hp : p ∈ D) :
    let g := fun q => -2*partialU D r q
    partialU D (partialU D g) p = -2*partialU D (partialU D (partialU D r)) p ∧
    partialV D (partialU D (partialU D g)) p =
      -2*partialU D (partialU D (partialU D (partialV D r))) p ∧
    partialU D (partialU D (partialU D g)) p =
      -2*partialU D (partialU D (partialU D (partialU D r))) p := by
  intro g
  have r2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have u3 : ContDiffOn ℝ 3 (partialU D r) D := contDiffOn_partialU hr hD
  have uu2 : ContDiffOn ℝ 2 (partialU D (partialU D r)) D := contDiffOn_partialU u3 hD
  have uuu1 : ContDiffOn ℝ 1 (partialU D (partialU D (partialU D r))) D :=
    contDiffOn_partialU uu2 hD
  have eq1 : EqOn (partialU D g) (fun q => -2*partialU D (partialU D r) q) D :=
    fun q hq => (gammaBar_oneN_jets hD hclosure hr hq).1
  have eq2 : EqOn (partialU D (partialU D g))
      (fun q => -2*partialU D (partialU D (partialU D r)) q) D := by
    intro q hq
    rw [partialU_congr eq1 hq, GT03.partialU_const_mul (-2) (hD q hq)
      (uu2.differentiableOn (by norm_num) q hq)]
  have commute1 : EqOn (partialV D (partialU D r)) (partialU D (partialV D r)) D :=
    fun q hq => (partialU_partialV_comm r2 hD hq (hclosure hq)).symm
  have commute2 : EqOn (partialV D (partialU D (partialU D r)))
      (partialU D (partialU D (partialV D r))) D := by
    intro q hq
    rw [← partialU_partialV_comm (u3.of_le (by norm_num)) hD hq (hclosure hq),
      partialU_congr commute1 hq]
  refine ⟨eq2 hp, ?_, ?_⟩
  · rw [partialV_congr eq2 hp, GT03.partialV_const_mul (-2) (hD p hp)
      (uuu1.differentiableOn (by norm_num) p hp),
      ← partialU_partialV_comm uu2 hD hp (hclosure hp), partialU_congr commute2 hp]
  · rw [partialU_congr eq2 hp, GT03.partialU_const_mul (-2) (hD p hp)
      (uuu1.differentiableOn (by norm_num) p hp)]

end CriticalCollapse.RiEps
