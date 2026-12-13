module

public import CriticalCollapse.Proofs.BnChainB.BackgroundJets
public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set RrChainB

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, first-strip sides).
The actual inverse power chart of the first strip has uniform derivatives
through order three over compact exponent and negative-coordinate sets.
The derivative bounds refer to the individual closed strip intervals. -/
theorem bncdCH_first_strip_power_jets {M T : Set ℝ}
    (hM : IsCompact M) (hT : IsCompact T) (hNeg : T ⊆ Iio (0 : ℝ)) :
    ∃ K ≥ 1, ∀ m ∈ M, ∀ a b : ℝ, a < b → Icc a b ⊆ T →
      ContDiffOn ℝ 3 (outgoingPowerInverse m) (Icc a b) ∧
      ∀ j : ℕ, j ≤ 3 → ∀ V ∈ Icc a b,
        |iteratedDerivWithin j (outgoingPowerInverse m) (Icc a b) V| ≤ K := by
  let D := (univ : Set ℝ) ×ˢ Iio (0 : ℝ)
  let S := M ×ˢ T
  let F := fun p : ℝ × ℝ => outgoingPowerInverse p.1 p.2
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_Iio (0:ℝ))
  have hSD : S ⊆ D := fun _ hp => ⟨mem_univ _,hNeg hp.2⟩
  have hV : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => -p.2) D := by fun_prop
  have hM₀ : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => 2*p.1) D := by fun_prop
  have hLog := hV.log (fun p hp => (neg_pos.mpr hp.2).ne')
  have hF : ContDiffOn ℝ 3 F D := by
    apply ((hM₀.mul hLog).exp.neg).congr
    intro p hp
    change -( -p.2)^(2*p.1) = -Real.exp ((2*p.1)*Real.log (-p.2))
    rw [Real.rpow_def_of_pos (neg_pos.mpr hp.2),mul_comm]
  obtain ⟨B,hB,bounds⟩ := bncdTU_compact_field_jets (F := fun _ => F) hD
    (hM.prod hT) hSD (fun _ => hF)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro m hm a b hab hI
  have hline : ∀ V ∈ Icc a b, (m,V) ∈ D :=
    fun V hV => hSD ⟨hm,hI hV⟩
  refine ⟨hF.comp (contDiffOn_const.prodMk contDiffOn_id) hline,?_⟩
  intro j hj V hV
  change |iteratedDerivWithin j (fun s => F (m,s)) (Icc a b) V| ≤ max 1 B
  rw [bncdTU_slice_jet hD (uniqueDiffOn_Icc hab) m hline j
    (hF.of_le (by exact_mod_cast hj)) V hV]
  exact (bounds 0 j hj _ ⟨hm,hI hV⟩).trans (le_max_right _ _)

end CriticalCollapse.BnChainB
