module

public import CriticalCollapse.Proofs.Skel.RR_F1_L4

@[expose] public section

namespace CriticalCollapse.Cond

open Set Skel

set_option autoImplicit false

/-- At an admissible parameter pair, the constant singleton containing a
second-order radius read in the strip-2 chart violates the audited contract. -/
theorem RR_F1_L4_not_all_read_sets {uRR epsRR uIn eps : ℝ} {eps1 : ℝ → ℝ}
    (huIn : uIn ∈ Ico (-uRR) 0) (heps : eps ∈ Ioo 0 (min epsRR (eps1 uIn))) :
    ¬ (∀ readsOnN : ℝ → ℝ → Set RR65SeamRead, RR_F1_L4 uRR epsRR eps1 readsOnN) := by
  intro h
  let read : RR65SeamRead := .transversal .radius 2 .vTilde
  have hread : RR65AllowedSeamRead read :=
    h (fun _ _ => {candidate | candidate = read}) uIn huIn eps heps read rfl
  exact hread

/-- Positive RR-P cutoffs give an admissible pair for the inherited `eps1`,
so quantifying over all read families already fails in the source range. -/
theorem RR_F1_L4_not_all_read_sets_on_inherited_range {uRR epsRR : ℝ}
    (huRR : 0 < uRR) (hepsRR : 0 < epsRR) :
    ¬ (∀ readsOnN : ℝ → ℝ → Set RR65SeamRead,
      RR_F1_L4 uRR epsRR Elem.eps1 readsOnN) := by
  let x := min uRR (1 / 2)
  have hx : 0 < x := lt_min huRR (by norm_num)
  have hxlt : x < 1 := (min_le_right uRR (1 / 2)).trans_lt (by norm_num)
  have hu : -x ∈ Ico (-uRR) 0 :=
    ⟨neg_le_neg (min_le_left uRR (1 / 2)), neg_neg_of_pos hx⟩
  have heps1 : 0 < Elem.eps1 (-x) := by
    rw [Elem.eps1, abs_neg, abs_of_pos hx]
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rwa [lt_div_iff₀ hx, one_mul]
  obtain ⟨eps, hlo, hhi⟩ := exists_between (lt_min hepsRR heps1)
  exact RR_F1_L4_not_all_read_sets hu (show eps ∈ Ioo 0 _ from ⟨hlo, hhi⟩)

/-- The obstruction applies to the cutoff witnesses of the landed RR-P
export, after intersecting its base cutoff with the later-strip cutoff. -/
theorem RR_F1_L4_not_all_read_sets_at_rrP_cutoffs {n : ℕ} {Λ η eps5 : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : 0 < η) (heps5 : 0 < eps5) :
    let rrP := RrChainA.rrP_source hn hΛ hη
    let curveBound := rrP.choose_spec.2.2
    let chartLowerBound := curveBound.choose_spec.2
    let chartUpperBound := chartLowerBound.choose_spec.2
    let baseCutoff := chartUpperBound.choose_spec.2
    ¬ (∀ readsOnN : ℝ → ℝ → Set RR65SeamRead,
      RR_F1_L4 rrP.choose (min baseCutoff.choose eps5) Elem.eps1 readsOnN) := by
  intro rrP curveBound chartLowerBound chartUpperBound baseCutoff
  exact RR_F1_L4_not_all_read_sets_on_inherited_range rrP.choose_spec.1
    (lt_min baseCutoff.choose_spec.1 heps5)

/-- The cutoff witnesses used in `RR_F1_CH` also admit a forbidden read
family. The first-strip cutoff choice cannot determine which seam reads
the second-strip run makes. -/
theorem RR_F1_L4_not_all_read_sets_at_rrF1CH_cutoffs {n : ℕ} {Λ A : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hA : 0 ≤ A) :
    let firstStrip := RrChainB.rr64B1_constructedSourceContract hn hΛ A hA
    ¬ (∀ readsOnN : ℝ → ℝ → Set RR65SeamRead,
      RR_F1_L4 firstStrip.choose firstStrip.choose_spec.2.choose Elem.eps1 readsOnN) := by
  intro firstStrip
  exact RR_F1_L4_not_all_read_sets_on_inherited_range firstStrip.choose_spec.1
    firstStrip.choose_spec.2.choose_spec.1

end CriticalCollapse.Cond
