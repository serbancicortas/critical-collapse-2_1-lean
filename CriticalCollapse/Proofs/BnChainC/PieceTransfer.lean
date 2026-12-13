module

public import CriticalCollapse.Proofs.GtCore148.HigherPatch
public import CriticalCollapse.Proofs.BnChainC.PieceClosure

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set GGGou2 GtCore148

/-- Graph nodes BNCD-THM and BN-05f (BNCD-CLOSE §1.3, §3.8):
restriction to a one-sided uniquely differentiable piece preserves each
canonical jet at exactly its available order. No extension or continuity
of an unspecified higher derivative is assumed. -/
theorem bncdThm_canonical_restrict {D Q : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {n i j : ℕ}
    (hsub : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ n f D) (hij : i+j ≤ n) :
    EqOn ((partialU Q)^[i] ((partialV Q)^[j] f))
      ((partialU D)^[i] ((partialV D)^[j] f)) Q := by
  let w := List.replicate i true++List.replicate j false
  have hw : w.length ≤ n := by simpa [w] using hij
  have he := gt22_words_subset hsub hQ hD w (hf.of_le (by exact_mod_cast hw))
  simpa only [w,gt22_word_append,gt22_word_replicate,Loc4b.pd,
    ite_true,Bool.false_eq_true,ite_false] using he

/-- Graph nodes BNCD-THM and BNC-D (BNCD-CLOSE §3.8):
the six closed-side rows cover the ambient polygon with a single
constant, and every within-piece canonical derivative is identified
with its ambient derivative, including seams. Piece covering and source
charts remain explicit source geometry to instantiate. -/
theorem bncdThm_six_piece_transfer
    {Λ δ : ℝ} {J : Set ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {P : Fin 6 → ℝ → Set (ℝ × ℝ)} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε))
    (hsub : ∀ l ε, ε ∈ J → P l ε ⊆ D ε)
    (hP : ∀ l ε, ε ∈ J → UniqueDiffOn ℝ (P l ε))
    (hcover : ∀ ε ∈ J, ∀ p ∈ D ε, ∃ l, p ∈ P l ε)
    (hrows : ∀ l : Fin 6, ∃ M > 0, ∀ ε ∈ J,
      ∀ p ∈ P l ε, δ ≤ p.2-p.1 →
        ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
          ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
            |((partialU (P l ε))^[i] ((partialV (P l ε))^[j] f)) p| ≤ M) :
    ∃ K > 0, ∀ ε ∈ J, ∀ p ∈ D ε, δ ≤ p.2-p.1 →
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
          |((partialU (D ε))^[i] ((partialV (D ε))^[j] f)) p| ≤ K := by
  classical
  choose M hM rows using hrows
  let K := 1+∑ l : Fin 6, M l
  have hsum : 0 ≤ ∑ l : Fin 6, M l := Finset.sum_nonneg (fun l _ => (hM l).le)
  have hK : 0 < K := by dsimp [K]; linarith
  have hMK (l : Fin 6) : M l ≤ K := by
    have hl := Finset.single_le_sum (fun j _ => (hM j).le) (Finset.mem_univ l)
    dsimp [K]
    linarith
  refine ⟨K,hK,?_⟩
  intro ε hε p hp hoff f hf i hi j hij
  obtain ⟨l,hl⟩ := hcover ε hε p hp
  have hf3 : ContDiffOn ℝ 3 f (D ε) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with hf | hf | hf | hf <;> subst f
    · exact (hs ε hε).2.2.2.1.of_le (by norm_num)
    · exact (hs ε hε).2.2.2.2.1
    · exact (hs ε hε).2.2.1.log (fun p hp => ((hs ε hε).2.2.2.2.2.1 p hp).ne')
    · exact (hs ε hε).2.2.1
  rw [← bncdThm_canonical_restrict (hsub l ε hε) (hP l ε hε) (hs ε hε).2.1 hf3 hij hl]
  exact (rows l ε hε p hl hoff f hf i hi j hij).trans (hMK l)

end CriticalCollapse.BnChainC
