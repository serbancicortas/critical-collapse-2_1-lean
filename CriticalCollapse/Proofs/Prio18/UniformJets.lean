module

public import CriticalCollapse.Proofs.Prio9.NullJets
public import CriticalCollapse.Proofs.BnChainA.ChartContinuity
public import CriticalCollapse.Proofs.BnChainA.InverseFourth
public import CriticalCollapse.Proofs.P66ExtB.IntegralCoordinate
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section
namespace CriticalCollapse.Prio18
open Set Filter Topology

/-- Graph node BNC-02(iv): compactness
bounds all vertical slice jets of a C3 function, with the same constant
for every parameter and every derivative through order three. -/
theorem bnc02_uniform_slice_jets {D : Set (ℝ × ℝ)} {J I : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hK : IsCompact (J ×ˢ I)) (hm : J ×ˢ I ⊆ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) :
    ∃ B ≥ (1:ℝ), ∀ ε ∈ J, ∀ j : ℕ, j ≤ 3 → ∀ x ∈ I,
      |iteratedDerivWithin j (fun v => f (ε,v)) I x| ≤ B := by
  have hone (j : ℕ) (hj : j ≤ 3) :
      ∃ B ≥ (1:ℝ), ∀ ε ∈ J, ∀ x ∈ I,
        |iteratedDerivWithin j (fun v => f (ε,v)) I x| ≤ B := by
    have hc : ContinuousOn ((partialV D)^[j] f) D :=
      (Calc.contDiffOn_iterate_partialV hD j 0
        (hf.of_le (by exact_mod_cast (show 0+j ≤ 3 by omega)))).continuousOn
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hm)
    refine ⟨max 1 B,le_max_left _ _,?_⟩
    intro ε hε x hx
    rw [Prio9.bn06_null_line_jets hD hI ε (fun v hv => hm ⟨hε,hv⟩) j
      (hf.of_le (by exact_mod_cast hj)) x hx]
    exact (show |((partialV D)^[j] f) (ε,x)| ≤ B by
      simpa only [Real.norm_eq_abs] using hB (ε,x) ⟨hε,hx⟩).trans (le_max_right _ _)
  have hind (k : ℕ) (hk : k ≤ 3) :
      ∃ B ≥ (1:ℝ), ∀ ε ∈ J, ∀ j : ℕ, j ≤ k → ∀ x ∈ I,
        |iteratedDerivWithin j (fun v => f (ε,v)) I x| ≤ B := by
    induction k with
    | zero =>
      obtain ⟨B,hB,hb⟩ := hone 0 (by omega)
      exact ⟨B,hB,fun ε hε j hj x hx => by simpa [Nat.eq_zero_of_le_zero hj] using hb ε hε x hx⟩
    | succ k ih =>
      obtain ⟨B,hB,hb⟩ := ih (by omega)
      obtain ⟨C,hC,hc⟩ := hone (k+1) hk
      refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
      intro ε hε j hj x hx
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact (hc ε hε x hx).trans (le_max_right _ _)
      · exact (hb ε hε j (by omega) x hx).trans (le_max_left _ _)
  exact hind 3 le_rfl

end CriticalCollapse.Prio18
