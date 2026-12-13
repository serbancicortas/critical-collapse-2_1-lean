module

public import CriticalCollapse.Proofs.Ren227.Main
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.Cm232
open Set

/-- Classical mixed derivative in main-2026-12-04.tex L2019–2031 and
L2185–2193: differentiate the frozen normal jet along the u interval.
This also defines the source's highest mixed derivative, whose existence
follows from the wave equation, without demanding an extra pure V derivative. -/
noncomputable def mixedV (I : Set ℝ) (D : Set (ℝ × ℝ)) (n : ℕ)
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun u => ((partialV D)^[n] f) (u,p.2)) I p.1

/-- Graph nodes P:renormalized-phi-lemma#commuted-equation-identity and
P:main-proposition-exterior-region#difference-system (L2019, L2185):
below the top order, the classical mixed derivative is the frozen partial. -/
theorem mixedV_eq_partialU {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hD : UniqueDiffOn ℝ (I ×ˢ J)) {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n+1 : ℕ) f (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    mixedV I (I ×ˢ J) n f p = partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[n] f) p := by
  have hd := Calc.contDiffOn_iterate_partialV hD n 1
    (hf.of_le (by norm_cast; omega))
  exact (Calc.hasDerivWithinAt_slice_partialU hp.2
    (hd.differentiableOn one_ne_zero p hp)).derivWithin (hI p.1 hp.1)

/-- Graph node P:main-proposition-exterior-region#difference-system
(L2176–2179): normal derivatives are linear under the source Ck regularity. -/
theorem normal_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (n : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    EqOn ((partialV D)^[n] (fun p => f p - g p))
      (fun p => ((partialV D)^[n] f) p - ((partialV D)^[n] g) p) D := by
  induction n generalizing f g with
  | zero => intro p hp; rfl
  | succ n ih =>
    have he : EqOn (partialV D (fun p => f p - g p))
        (fun p => partialV D f p - partialV D g p) D := fun p hp =>
      DoubleNull.partialV_sub (hD p hp)
        (hf.differentiableOn (by simp) p hp) (hg.differentiableOn (by simp) p hp)
    intro p hp
    rw [Function.iterate_succ_apply, Calc.iterate_partialV_congr n he hp,
      ih (Calc.contDiffOn_partialV hD hf) (Calc.contDiffOn_partialV hD hg) hp,
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]

/-- Graph nodes P:renormalized-phi-lemma#commuted-equation-identity and
P:main-proposition-exterior-region#difference-system (L2019, L2185):
the PDE supplies every source mixed scalar derivative, including order k+1. -/
theorem scalar_mixed {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) {k i : ℕ} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω r φ)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) (hi : i+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    mixedV I (I ×ˢ J) (i+1) φ p =
      ((partialV (I ×ˢ J))^[i] (Ode4.bn08PhiSource (I ×ˢ J) r φ)) p := by
  exact ((Bnc04b.auxiliaryVanishingJets_transverseDerivatives hI hJ hIn hJn hs hr).1
    i hi p hp).1.derivWithin (Calc.uniqueDiffOn_of_ordConnected hI hIn p.1 hp.1)

/-- Graph node P:main-proposition-exterior-region#difference-system
(L2185): subtraction of the source mixed jets, including the top one. -/
theorem mixedV_sub {I J : Set ℝ} (_hI : UniqueDiffOn ℝ I)
    (hD : UniqueDiffOn ℝ (I ×ˢ J)) {n : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (I ×ˢ J)) (hg : ContDiffOn ℝ n g (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J)
    (hfu : DifferentiableWithinAt ℝ
      (fun u => ((partialV (I ×ˢ J))^[n] f) (u,p.2)) I p.1)
    (hgu : DifferentiableWithinAt ℝ
      (fun u => ((partialV (I ×ˢ J))^[n] g) (u,p.2)) I p.1) :
    mixedV I (I ×ˢ J) n (fun q => f q - g q) p =
      mixedV I (I ×ˢ J) n f p - mixedV I (I ×ˢ J) n g p := by
  unfold mixedV
  have he : EqOn (fun u => ((partialV (I ×ˢ J))^[n] (fun q => f q - g q)) (u,p.2))
      (fun u => ((partialV (I ×ˢ J))^[n] f) (u,p.2) -
        ((partialV (I ×ˢ J))^[n] g) (u,p.2)) I :=
    fun u hu => normal_sub hD n hf hg ⟨hu,hp.2⟩
  rw [derivWithin_congr he (he hp.1)]
  exact derivWithin_sub hfu hgu

end CriticalCollapse.Cm232
