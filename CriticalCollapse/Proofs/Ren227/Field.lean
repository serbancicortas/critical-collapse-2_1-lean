module

public import CriticalCollapse.Proofs.Ren227.Taylor

@[expose] public section
namespace CriticalCollapse.Ren227
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1996–1998): the definition is exactly phi_aux minus phi(u,0) minus
the sum of terms of orders 1 through k, in the source's order. -/
theorem renormalizedScalarField_eq (k : ℕ) (B : Set (ℝ × ℝ))
    (φ φa : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    renormalizedScalarField k B φ φa p = φa p - φ (p.1,0) -
      ∑ i ∈ Finset.range k, p.2^(i+1) / ((i+1).factorial : ℝ) *
        ((partialV B)^[i+1] φ) (p.1,0) := by
  unfold renormalizedScalarField Ode.taylorPoly
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one, div_one]
  have he : (∑ i ∈ Finset.range k,
      ((partialV B)^[i+1] φ) (p.1,0) * p.2^(i+1) / ((i+1).factorial : ℝ)) =
      ∑ i ∈ Finset.range k, p.2^(i+1) / ((i+1).factorial : ℝ) *
        ((partialV B)^[i+1] φ) (p.1,0) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1981, L1996–2003): every background Taylor coefficient, including
the top coefficient, is differentiable along the ingoing interval.
This is derived from the landed PDE transport result, with no extra
regularity premise on the background. -/
theorem backgroundCoefficients_differentiable {a b : ℝ} {K : Set ℝ}
    (hab : a < b) (hK : K.OrdConnected) (hKn : K.Nontrivial) (h0 : (0 : ℝ) ∈ K)
    {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ K) Ω2 r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ K, 0 < r p) :
    ∀ i ≤ k, DifferentiableOn ℝ
      (fun u => ((partialV (Icc a b ×ˢ K))^[i] φ) (u,0)) (Icc a b) := by
  have hIn : (Icc a b).Nontrivial := ⟨a, ⟨le_rfl, hab.le⟩,
    b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  have htop := Bnc04b.auxiliaryVanishingJets_transverseDerivatives
    ordConnected_Icc hK hIn hKn hs hr
  intro i hi u hu
  cases i with
  | zero =>
    have hφ : DifferentiableOn ℝ φ (Icc a b ×ˢ K) :=
      hs.2.2.2.2.1.differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hs.1; omega))
    exact (Calc.hasDerivWithinAt_slice_partialU h0 (hφ (u,0) ⟨hu,h0⟩)).differentiableWithinAt
  | succ i => exact (htop.1 i hi (u,0) ⟨hu,h0⟩).1.differentiableWithinAt

/-- Graph node P:main-proposition-auxiliary-exterior-region#renormalized-field-definition
(L1996–2003), consumer helper: given precisely the scalar-jet conclusion
of the predecessor and the outgoing scalar datum, the correction vanishes
on both edges, including every frozen V derivative through order k.
The arbitrary domain D need only be the classical auxiliary domain. -/
theorem renormalizedFieldDefinition_of_inputs {a b : ℝ} {K J : Set ℝ}
    (hab : a < b) (hK : K.OrdConnected) (hKn : K.Nontrivial) (h0 : (0 : ℝ) ∈ K)
    {k : ℕ} {Λ : ℝ} {Ω2 r φ φa : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ K) Ω2 r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ K, 0 < r p)
    {D : Set (ℝ × ℝ)} (hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ))
    (hD : UniqueDiffOn ℝ D) (hφa : ContDiffOn ℝ k φa D)
    (hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D)
    (hTaylor : ∀ V ∈ J, φa (b,V) = Ode.taylorPoly k
      (fun i => ((partialV (Icc a b ×ˢ K))^[i] φ) (b,0)) V)
    (hjets : ∀ u ∈ Icc a b, ∀ j ≤ k,
      ((partialV D)^[j] φa) (u,0) =
        ((partialV (Icc a b ×ˢ K))^[j] φ) (u,0)) :
    (∀ V ∈ J, renormalizedScalarField k (Icc a b ×ˢ K) φ φa (b,V) = 0) ∧
    (∀ u ∈ Icc a b,
      renormalizedScalarField k (Icc a b ×ˢ K) φ φa (u,0) = 0 ∧
      ∀ j ≤ k, ((partialV D)^[j]
        (renormalizedScalarField k (Icc a b ×ˢ K) φ φa)) (u,0) = 0) := by
  let c := fun i u => ((partialV (Icc a b ×ˢ K))^[i] φ) (u,0)
  have hc : ∀ i ≤ k, DifferentiableOn ℝ (c i) (Icc a b) :=
    backgroundCoefficients_differentiable hab hK hKn h0 hs hr
  have hrep : renormalizedScalarField k (Icc a b ×ˢ K) φ φa =
      fun p => φa p - taylorVPart k c 0 p := by
    funext p
    rw [taylorVPart_eq]
    rfl
  have hz : ∀ u ∈ Icc a b, ∀ j ≤ k, ((partialV D)^[j]
      (renormalizedScalarField k (Icc a b ×ˢ K) φ φa)) (u,0) = 0 := by
    intro u hu j hj
    rw [hrep, iterate_partialV_sub_taylor hDI hD hφa c hc hj (hbottom u hu)]
    dsimp only
    rw [taylorVPart_zero k c hj u, hjets u hu j hj]
    exact sub_self _
  constructor
  · intro V hV
    exact sub_eq_zero.mpr (hTaylor V hV)
  · intro u hu
    exact ⟨hz u hu 0 (Nat.zero_le k), hz u hu⟩

end CriticalCollapse.Ren227
