module

public import CriticalCollapse.Proofs.Cm232.Wave
public import CriticalCollapse.Proofs.Cm232.TaylorJets

@[expose] public section
namespace CriticalCollapse.Cm232
open Set

/-- Source main-2026-12-04.tex L2008–2012 and STATEMENTS-S5-S6 §1.5
(L306–310): F_aux^i is the residual of the commuted scalar equation.
This is the recommended source definition of the inhomogeneous term. -/
noncomputable def renormalizedForcing (I : Set ℝ) (D : Set (ℝ × ℝ))
    (r ψ : ℝ × ℝ → ℝ) (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  2 * mixedV I D (i+1) ψ p + partialU D r p / r p * ((partialV D)^[i+1] ψ) p +
    partialV D r p / r p * mixedV I D i ψ p + waveCommutator I D r ψ i p

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024): every scalar normal jet has a classical u derivative along the
source interval, including its top jet, by the landed transport theorem. -/
theorem scalar_jet_differentiable_u {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) {k : ℕ} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω r φ)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) {n : ℕ} (hn : n ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    DifferentiableWithinAt ℝ (fun u => ((partialV (I ×ˢ J))^[n] φ) (u,p.2)) I p.1 := by
  cases n with
  | zero =>
    exact (Calc.hasDerivWithinAt_slice_partialU hp.2
      (hs.2.2.2.2.1.differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hs.1; omega))
        p hp)).differentiableWithinAt
  | succ n =>
    exact ((Bnc04b.auxiliaryVanishingJets_transverseDerivatives hI hJ hIn hJn hs hr).1
      n hn p hp).1.differentiableWithinAt

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024): Taylor subtraction also subtracts the actual mixed derivatives,
without asserting any unavailable higher tangential regularity. -/
theorem mixed_sub_taylor {I J : Set ℝ} (hI : UniqueDiffOn ℝ I)
    (hD : UniqueDiffOn ℝ (I ×ˢ J)) {k n : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (I ×ˢ J)) (c : ℕ → ℝ → ℝ)
    (hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) I) (hn : n ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J)
    (hfu : DifferentiableWithinAt ℝ
      (fun u => ((partialV (I ×ˢ J))^[n] f) (u,p.2)) I p.1) :
    mixedV I (I ×ˢ J) n (fun q => f q - Ren227.taylorVPart k c 0 q) p =
      mixedV I (I ×ˢ J) n f p -
        Ren227.taylorVPart k (fun j u => derivWithin (c j) I u) n p := by
  have he := Ren227.iterate_partialV_sub_taylor
    (fun q hq => ⟨hq.1,mem_univ _⟩) hD hf c hc hn
  have hes : EqOn
      (fun u => ((partialV (I ×ˢ J))^[n] (fun q => f q - Ren227.taylorVPart k c 0 q)) (u,p.2))
      (fun u => ((partialV (I ×ˢ J))^[n] f) (u,p.2) - Ren227.taylorVPart k c n (u,p.2)) I :=
    fun u hu => he ⟨hu,hp.2⟩
  unfold mixedV
  rw [derivWithin_congr hes (hes hp.1), derivWithin_fun_sub hfu
    (taylor_hasDeriv_u hI k c hc n hp.1).differentiableWithinAt,
    (taylor_hasDeriv_u hI k c hc n hp.1).derivWithin (hI p.1 hp.1)]

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024–2031), Taylor-substitution step: the residual is the negative
commuted wave operator applied to the explicit Taylor part. -/
theorem renormalized_residual_taylor {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) {k i : ℕ} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω r φ)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) (c : ℕ → ℝ → ℝ)
    (hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) I) (hi : i+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    renormalizedForcing I (I ×ˢ J) r
      (fun q => φ q - Ren227.taylorVPart k c 0 q) i p =
      -2 * Ren227.taylorVPart k (fun j u => derivWithin (c j) I u) (i+1) p -
        ∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) *
          (partialU (I ×ˢ J) ((partialV (I ×ˢ J))^[l] (fun q => Real.log (r q))) p *
            Ren227.taylorVPart k c (i-l+1) p +
          ((partialV (I ×ˢ J))^[l+1] (fun q => Real.log (r q))) p *
            Ren227.taylorVPart k (fun j u => derivWithin (c j) I u) (i-l) p) := by
  let D := I ×ˢ J
  let dc := fun j u => derivWithin (c j) I u
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hnormal {n : ℕ} (hn : n ≤ k) : EqOn
      ((partialV D)^[n] (fun q => φ q - Ren227.taylorVPart k c 0 q))
      (fun q => ((partialV D)^[n] φ) q - Ren227.taylorVPart k c n q) D :=
    Ren227.iterate_partialV_sub_taylor
      (fun q hq => ⟨hq.1,mem_univ _⟩) hs.2.1 hs.2.2.2.2.1 c hc hn
  have hmix : ∀ n ≤ k, mixedV I D n (fun q => φ q - Ren227.taylorVPart k c 0 q) p =
      mixedV I D n φ p - Ren227.taylorVPart k dc n p := by
    intro n hn
    exact mixed_sub_taylor hIU hs.2.1 hs.2.2.2.2.1 c hc hn hp
      (scalar_jet_differentiable_u hI hJ hIn hJn hs hr hn hp)
  have hcomm : waveCommutator I D r (fun q => φ q - Ren227.taylorVPart k c 0 q) i p =
      waveCommutator I D r φ i p -
        ∑ j ∈ Finset.range i, (i.choose (j+1) : ℝ) *
          (partialU D ((partialV D)^[j+1] (fun q => Real.log (r q))) p *
            Ren227.taylorVPart k c (i-(j+1)+1) p +
          ((partialV D)^[j+2] (fun q => Real.log (r q))) p *
            Ren227.taylorVPart k dc (i-(j+1)) p) := by
    unfold waveCommutator
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hnormal (show i-(j+1)+1 ≤ k by omega) hp, hmix _ (by omega)]
    ring
  have hw := scalar_commuted hI hJ hIn hJn hs hr hi hp
  obtain ⟨hU,hV⟩ := log_coefficients hs.2.1
    (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
  unfold renormalizedForcing
  rw [hmix _ hi, hnormal hi hp, hmix _ (show i ≤ k by omega), hcomm,
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero,
    id_eq, Nat.sub_zero, Nat.zero_add, Function.iterate_one]
  rw [hU,hV]
  linear_combination hw

end CriticalCollapse.Cm232
