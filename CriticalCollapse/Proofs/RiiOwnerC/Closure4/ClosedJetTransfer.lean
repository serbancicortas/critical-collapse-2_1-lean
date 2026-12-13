module

public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section
namespace CriticalCollapse.RiiOwnerC.Closure4
open Set

/-- Region II closed-extension calculus (arXiv v1 L.1880):
all coordinate words through order three agree for two representatives
that coincide on a unique-derivative subdomain. The two within domains
are retained explicitly. -/
theorem closedJetTransfer_three {P S : Set (ℝ × ℝ)}
    (hP : UniqueDiffOn ℝ P) (hS : UniqueDiffOn ℝ S) (hPS : P ⊆ S)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f S) (hg : ContDiffOn ℝ 3 g P)
    (he : EqOn f g P) :
    EqOn (partialU S f) (partialU P g) P ∧
    EqOn (partialV S f) (partialV P g) P ∧
    EqOn (partialU S (partialU S f)) (partialU P (partialU P g)) P ∧
    EqOn (partialU S (partialV S f)) (partialU P (partialV P g)) P ∧
    EqOn (partialV S (partialV S f)) (partialV P (partialV P g)) P ∧
    EqOn (partialU S (partialU S (partialV S f))) (partialU P (partialU P (partialV P g))) P ∧
    EqOn (partialU S (partialV S (partialV S f))) (partialU P (partialV P (partialV P g))) P ∧
    EqOn (partialV S (partialV S (partialV S f))) (partialV P (partialV P (partialV P g))) P := by
  have ww (j : ℕ) (hj : j ≤ 3) (w : Fin j → Bool) :=
    B0.Hyp51.word_eq_common hS hP hP hPS Subset.rfl hf hg he j hj w
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
      ww 1 (by omega) ![true]
  · simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
      ww 1 (by omega) ![false]
  · simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
      ww 2 (by omega) ![true,true]
  · simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
      ww 2 (by omega) ![true,false]
  · simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
      ww 2 (by omega) ![false,false]
  · simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
      ww 3 (by omega) ![true,true,false]
  · simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
      ww 3 (by omega) ![true,false,false]
  · simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
      ww 3 (by omega) ![false,false,false]

/-- Region II fourth-radius closed-extension calculus (arXiv v1 L.1874--1821):
the four outgoing within derivatives agree on the common source domain. -/
theorem closedJetTransfer_four {P S : Set (ℝ × ℝ)}
    (hP : UniqueDiffOn ℝ P) (hS : UniqueDiffOn ℝ S) (hPS : P ⊆ S)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 4 f S) (hg : ContDiffOn ℝ 4 g P)
    (he : EqOn f g P) :
    EqOn (partialV S (partialV S (partialV S (partialV S f))))
      (partialV P (partialV P (partialV P (partialV P g)))) P := by
  simpa [B0.reg41Word,B0.reg41Partial_true,B0.reg41Partial_false,Fin.tail] using
    B0.Hyp51.word_eq_common hS hP hP hPS Subset.rfl hf hg he 4 le_rfl
      (fun _ => false)

end CriticalCollapse.RiiOwnerC.Closure4
