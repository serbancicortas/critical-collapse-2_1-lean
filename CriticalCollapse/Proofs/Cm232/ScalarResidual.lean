module

public import CriticalCollapse.Proofs.Cm232.Residual
public import CriticalCollapse.Proofs.Cm232.ScalarWave

@[expose] public section
namespace CriticalCollapse.Cm232.ScalarOnly
open Set

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024): every scalar normal jet has a classical u derivative along the
source interval, including its top jet, by the landed transport theorem. -/
theorem scalar_jet_differentiable_u {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (_hIn : I.Nontrivial) (hJn : J.Nontrivial) {k : ℕ} (hk : 2 ≤ k)
    {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hR : ContDiffOn ℝ (k+1 : ℕ) r (I ×ˢ J))
    (hPhi : ContDiffOn ℝ k φ (I ×ˢ J))
    (hWave : ∀ p ∈ I ×ˢ J, 2*r p*partialU (I ×ˢ J) (partialV (I ×ˢ J) φ) p =
      -(partialU (I ×ˢ J) r p*partialV (I ×ˢ J) φ p) -
        partialV (I ×ˢ J) r p*partialU (I ×ˢ J) φ p)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) {n : ℕ} (hn : n ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    DifferentiableWithinAt ℝ (fun u => ((partialV (I ×ˢ J))^[n] φ) (u,p.2)) I p.1 := by
  cases n with
  | zero =>
    exact (Calc.hasDerivWithinAt_slice_partialU hp.2
      (hPhi.differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hk; omega))
        p hp)).differentiableWithinAt
  | succ n =>
    exact (scalar_jet_hasDeriv hI hJ hJn hk hD hR hPhi hWave hr hn hp).differentiableWithinAt

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2024–2031), Taylor-substitution step: the residual is the negative
commuted wave operator applied to the explicit Taylor part. -/
theorem renormalized_residual_taylor {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) {k i : ℕ} (hk : 2 ≤ k)
    {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hR : ContDiffOn ℝ (k+1 : ℕ) r (I ×ˢ J))
    (hPhi : ContDiffOn ℝ k φ (I ×ˢ J))
    (hWave : ∀ p ∈ I ×ˢ J, 2*r p*partialU (I ×ˢ J) (partialV (I ×ˢ J) φ) p =
      -(partialU (I ×ˢ J) r p*partialV (I ×ˢ J) φ p) -
        partialV (I ×ˢ J) r p*partialU (I ×ˢ J) φ p)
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
      (fun q hq => ⟨hq.1,mem_univ _⟩) hD hPhi c hc hn
  have hmix : ∀ n ≤ k, mixedV I D n (fun q => φ q - Ren227.taylorVPart k c 0 q) p =
      mixedV I D n φ p - Ren227.taylorVPart k dc n p := by
    intro n hn
    exact mixed_sub_taylor hIU hD hPhi c hc hn hp
      (scalar_jet_differentiable_u hI hJ hIn hJn hk hD hR hPhi hWave hr hn hp)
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
  have hw := scalar_commuted hI hJ hIn hJn hk hD hR hPhi hWave hr hi hp
  obtain ⟨hU,hV⟩ := log_coefficients hD
    (hR.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
  unfold renormalizedForcing
  rw [hmix _ hi, hnormal hi hp, hmix _ (show i ≤ k by omega), hcomm,
    Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero,
    id_eq, Nat.sub_zero, Nat.zero_add, Function.iterate_one]
  rw [hU,hV]
  linear_combination hw

end CriticalCollapse.Cm232.ScalarOnly
