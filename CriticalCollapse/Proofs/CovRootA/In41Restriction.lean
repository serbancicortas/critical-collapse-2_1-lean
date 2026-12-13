module

public import CriticalCollapse.Proofs.CovRootA.Jets
public import CriticalCollapse.Proofs.B0x287.S1
public import CriticalCollapse.Proofs.Mono.CovReg

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0

/-- Graph node COV-RESTRICT-BG, convention
adapter: the source pure-V coordinate word is the iterate of the frozen partialV. -/
theorem reg41PureVWord_eq_iterate (D : Set (ℝ × ℝ)) (j : ℕ)
    (f : ℝ × ℝ → ℝ) : reg41PureVWord D j f = (partialV D)^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih => rw [reg41PureVWord, ih, Function.iterate_succ_apply']

/-- Graph node COV-RESTRICT-BG, qualitative
Region II clauses: the all-orders solution and all six pure-V extension statements
restrict. This helper does not assert the quantitative IN41-c or C1 matching clause. -/
theorem covRestrictBg_in41_qualitative {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn u1 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0)
    (hu1 : uIn ≤ u1)
    (hB0IN41ab :
      (∀ k : ℕ, 2 ≤ k →
        IsDoubleNullSolution k Λ (toUV n '' regionII n Λ uIn) Ω2 r φ) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
          (reg41PureVWord (toUV n '' regionII n Λ uIn) j φ) ∧
        Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
          (reg41PureVWord (toUV n '' regionII n Λ uIn) j
            (fun p => Real.log (Ω2 p)))) :
    (∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (toUV n '' regionII n Λ u1) Ω2 r φ) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      Reg41Ext (toUV n '' regionII n Λ u1) (coneC0minus u1)
        (reg41PureVWord (toUV n '' regionII n Λ u1) j φ) ∧
      Reg41Ext (toUV n '' regionII n Λ u1) (coneC0minus u1)
        (reg41PureVWord (toUV n '' regionII n Λ u1) j
          (fun p => Real.log (Ω2 p))) := by
  have hsub : toUV n '' regionII n Λ u1 ⊆ toUV n '' regionII n Λ uIn := by
    apply image_mono
    rw [regionII_restrict hu1]
    exact inter_subset_left
  have hcone : coneC0minus u1 ⊆ coneC0minus uIn := by
    rw [coneC0minus_restrict hu1]
    exact inter_subset_left
  have hD := (B0x287.s1Region_domain hn (uIn := uIn) hΛ).unique
  have hQ := (B0x287.s1Region_domain hn (uIn := u1) hΛ).unique
  have hs := hB0IN41ab.1 3 (by norm_num)
  have hφ : ContDiffOn ℝ 3 φ (toUV n '' regionII n Λ uIn) := hs.2.2.2.2.1
  have hl : ContDiffOn ℝ 3 (fun p => Real.log (Ω2 p))
      (toUV n '' regionII n Λ uIn) :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hjet : ∀ {f : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 3 f (toUV n '' regionII n Λ uIn) →
      ∀ j : ℕ, j ≤ 3 → EqOn (reg41PureVWord (toUV n '' regionII n Λ u1) j f)
        (reg41PureVWord (toUV n '' regionII n Λ uIn) j f)
        (toUV n '' regionII n Λ u1) := by
    intro f hf j hj
    rw [reg41PureVWord_eq_iterate, reg41PureVWord_eq_iterate]
    exact iteratePartialV_subset hsub hD hQ j (hf.of_le (by exact_mod_cast hj))
  have hext : ∀ {f : ℝ × ℝ → ℝ},
      ContDiffOn ℝ 3 f (toUV n '' regionII n Λ uIn) →
      ∀ j : ℕ, j ≤ 3 →
        Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
          (reg41PureVWord (toUV n '' regionII n Λ uIn) j f) →
        Reg41Ext (toUV n '' regionII n Λ u1) (coneC0minus u1)
          (reg41PureVWord (toUV n '' regionII n Λ u1) j f) := by
    intro f hf j hj he
    obtain ⟨F, hF, hFe⟩ := he
    exact ⟨F, hF.mono (union_subset_union hsub hcone),
      fun p hp => (hFe (hsub hp)).trans ((hjet hf j hj) hp).symm⟩
  refine ⟨fun k hk => Model2.isDoubleNullSolution_mono (hB0IN41ab.1 k hk) hsub hQ, ?_⟩
  intro j hj1 hj3
  obtain ⟨hφe, hle⟩ := hB0IN41ab.2 j hj1 hj3
  exact ⟨hext hφ j hj3 hφe, hext hl j hj3 hle⟩

/-- Graph node COV-RESTRICT-DERIVED, REG41 source
input restriction: Q0, the compact-rectangle lower bound, and the six Q1' clauses
hold for the same fields on the smaller region. This is an input adapter, not an
assumption of the REG41 conclusion at the new cone. -/
theorem covRestrictDerived_reg41_inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn u1 : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0)
    (hu1 : uIn ≤ u1) (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41Inputs n Λ u1 Ω2 r φ := by
  obtain ⟨hs, he⟩ := covRestrictBg_in41_qualitative hn hΛ hu1
    ⟨h.smoothSolution, h.pureVExtensions⟩
  refine ⟨hs, ?_, he⟩
  intro uEnd huEnd V1 hV1
  obtain ⟨c, hc, hbound⟩ := h.radiusLowerBoundOnRectangles uEnd huEnd V1 hV1
  exact ⟨c, hc, fun p hp => hbound p ⟨⟨hu1.trans hp.1.1, hp.1.2⟩, hp.2⟩⟩

end CriticalCollapse.CovRootA
