module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripMixedDomain
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom NCData Elem EpsChainB LocRi191 RrChainC Rrx294

set_option autoImplicit false

/-- The literal real-index power chart is smooth on the negative half-line. -/
theorem rr64b_powerChart {c Λ uIn eps : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hd : cEps c eps ≠ 0) :
    ContDiffOn ℝ ⊤ (firstStripPowerV c eps) (Iio 0) ∧
      ∀ p ∈ firstStrip c Λ uIn eps, firstStripPowerV c eps p.2 < 0 := by
  refine ⟨?_, ?_⟩
  · refine (show ContDiffOn ℝ ⊤ (fun x : ℝ => -(-x) ^ (1 / (2 * firstStripIndex c eps)))
        (Iio 0) from
      (contDiffOn_id.neg.rpow_const_of_ne fun x hx => (neg_pos.mpr hx).ne').neg).congr ?_
    intro x hx
    simp only [firstStripPowerV, abs_of_neg (show x < 0 from hx)]
  · intro p hp
    exact neg_neg_of_pos (Real.rpow_pos_of_pos
      (abs_pos.mpr (firstStrip_negativeOutgoing hΛ he hd p hp).ne) _)

/-- On uniform source cutoffs, the union of Region I and the first strip is
the prescribed mixed domain. -/
theorem rr64b_mixedDomain {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U E : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ eps, 0 < eps → eps ≤ E →
      regionIEps uIn (uEps eps) (b0c n) Λ eps ∪ firstStrip (b0c n) Λ uIn eps =
        kM uIn (uEps eps) (epsilonSeam (b0c n) Λ eps) := by
  obtain ⟨U, hU, hU₁, E, hE, hE₁₆, hCurve⟩ :=
    MiscBGB.bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  refine ⟨U, E, hU, hU₁, hE, hE₁₆, ?_⟩
  intro uIn hu eps he heE
  have hd : cEps (b0c n) eps ≠ 0 :=
    mul_ne_zero (by linarith [heE.trans hE₁₆]) (b0Par_c_pos n hn).ne'
  have htop : epsilonSeam (b0c n) Λ eps < 0 :=
    vCurveEps_neg _ _ _ _ hΛ hd (uEps_neg he)
  have hStrip : firstStrip (b0c n) Λ uIn eps =
      {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        vCurveEps (b0c n) Λ eps p.1 ≤ p.2 ∧ p.2 ≤ epsilonSeam (b0c n) Λ eps} := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2.1, hp.2⟩,
      fun hp => ⟨⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2.trans htop.le⟩, hp.2.2⟩⟩
  rw [hStrip]
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  exact MiscBGB.firstStrip_rawDomain_eq_mixed (uEps_neg he).le
    (fun u hu => (hCurve eps uIn u he heE hAbs hu).2.2.1)

/-- The prescribed mixed development supplies the C² solution needed by both
audited interfaces after uniformly shrinking the two cutoffs. -/
theorem rr64b_solutionOnMixedUnion {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let X := epsilonSeam c Λ eps
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        t < X → kM uIn t X ⊆ D → IsDoubleNullSolution 3 Λ D Ω r φ →
        IsDoubleNullSolution 2 Λ (regionIEps uIn t c Λ eps ∪ firstStrip c Λ uIn eps) Ω r φ := by
  obtain ⟨U, e, hU, _, he, _, hMixed⟩ := rr64b_mixedDomain hn hΛ
  refine ⟨min U (1 / 2), lt_min hU (by norm_num), e, he, ?_⟩
  intro uIn hu eps hε c t X D Ω r φ htX hSub hSol
  have hu₁ : -1 < uIn :=
    (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)).trans_le
      ((neg_le_neg (min_le_right U (1 / 2))).trans hu.1)
  have hu₀ : uIn < 0 := hu.2
  have hε₀ : 0 < eps := hε.1
  have hε₁ := hε.2.trans_le (min_le_right e (eps1 uIn))
  have hut : uIn < t := ((bn01_between_iff hu₀ hu₁ hε₀).mpr hε₁).1
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U (1 / 2))).trans hu.1, hu₀⟩
  rw [hMixed uIn huU eps hε₀ (hε.2.le.trans (min_le_left _ _))]
  exact gtContU_solution_two (Model2.isDoubleNullSolution_mono hSol hSub (gtContU_uniqueDiff_kM hut htX))

end CriticalCollapse.Cond
