module

public import CriticalCollapse.Proofs.Gcc258.BncExist
public import CriticalCollapse.Proofs.Gcc258.BncNull

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238

/-- Graph node BNC09-01S(b), chaining compatibility:
every finite coordinate jet restricts to a smaller domain with unique
within-domain derivatives at precisely its available classical order. -/
theorem bnc0901S_word_subset {D E : Set (ℝ × ℝ)}
    (hsub : E ⊆ D) (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (d : Fin n → Bool) :
    EqOn ((List.ofFn d).foldr (fun b g => pd E b g) f)
      ((List.ofFn d).foldr (fun b g => pd D b g) f) E := by
  induction n generalizing f with
  | zero => intro p hp; simp
  | succ n ih =>
    intro p hp
    rw [GC3.foldr_ofFn_succ,GC3.foldr_ofFn_succ]
    have he : EqOn (pd E (d (Fin.last n)) f) (pd D (d (Fin.last n)) f) E :=
      fun q hq => pd_subset hsub hE (GC3.differentiableOn_of_succ hf) _ hq
    exact (CtxHol.ctxHol_word_congr he _ hp).trans
      (ih (GC3.pd_contDiffOn hD hf _) _ hp)

/-- Graph node BNC09-01S(b), chaining compatibility:
two classical local models agreeing on a common smaller domain have the
same original-domain top jets there. Neither a jet equality nor a global
extension of either field is assumed. -/
theorem bnc0901S_words_agree {D E Q : Set (ℝ × ℝ)}
    (hQD : Q ⊆ D) (hQE : Q ⊆ E)
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E) (hQ : UniqueDiffOn ℝ Q)
    (n : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D)
    (hg : ContDiffOn ℝ n g E) (he : EqOn f g Q) (d : Fin n → Bool) :
    EqOn ((List.ofFn d).foldr (fun b g => pd D b g) f)
      ((List.ofFn d).foldr (fun b g => pd E b g) g) Q := by
  intro p hp
  exact ((bnc0901S_word_subset hQD hD hQ n hf d hp).symm.trans
    (CtxHol.ctxHol_word_congr he _ hp)).trans
      (bnc0901S_word_subset hQE hE hQ n hg d hp)

/-- Graph node BNC09-01S(b), chaining compatibility:
centre uniqueness proves agreement of any two actual Sigma models on
every positive-width common subtriangle, including its closed boundary.
Together with bnc0901S_words_agree this transfers all the estimated jets. -/
theorem bnc0901S_overlappingSolutions {Λ t₁ δ₁ t₂ δ₂ a s : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hs : 0 < s)
    (hsub₁ : deltaJ a s ⊆ deltaJ t₁ δ₁)
    (hsub₂ : deltaJ a s ⊆ deltaJ t₂ δ₂)
    {F : ℝ → ℝ} {X Y : Triple}
    (hX : X ∈ classUJ Λ F t₁ δ₁) (hY : Y ∈ classUJ Λ F t₂ δ₂) :
    EqOn X.1 Y.1 (deltaJ a s) ∧ EqOn X.2.1 Y.2.1 (deltaJ a s) ∧
      EqOn X.2.2 Y.2.2 (deltaJ a s) := by
  have H := gtCt14Uniqueness hs
    (gtCt14Uniqueness_restrictClass hδ₁ hs hsub₁ hX)
    (gtCt14Uniqueness_restrictClass hδ₂ hs hsub₂ hY)
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact congrArg Prod.fst (H hp)
  · intro p hp
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (H hp)
  · intro p hp
    exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (H hp)

end CriticalCollapse.Gcc258
