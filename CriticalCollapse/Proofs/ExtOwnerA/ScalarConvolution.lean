module

public import CriticalCollapse.Proofs.Cm232.ScalarWave

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2135–2140): the actual differentiated scalar source is the full
binomial convolution of logarithmic radius coefficients and scalar jets.
The highest mixed derivative is supplied by the PDE. -/
theorem scalar_source_convolution {a b T Λ : ℝ} {k i : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hi : i+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
    2*((partialV (Icc a b ×ˢ Icc 0 T))^[i]
      (Ode4.bn08PhiSource (Icc a b ×ˢ Icc 0 T) r φ)) p =
      -(∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (partialU (Icc a b ×ˢ Icc 0 T)
          ((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) p *
          ((partialV (Icc a b ×ˢ Icc 0 T))^[i-j+1] φ) p +
        ((partialV (Icc a b ×ˢ Icc 0 T))^[j+1] (fun p => Real.log (r p))) p *
          Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) (i-j) φ p)) := by
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have he := Cm232.scalar_commuted ordConnected_Icc ordConnected_Icc hIn hJn hs hr hi hp
  have hm := Cm232.scalar_mixed ordConnected_Icc ordConnected_Icc hIn hJn hs hr hi hp
  rw [hm] at he
  have hc := Cm232.log_coefficients hs.2.1
    (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Function.iterate_zero_apply,
    Nat.sub_zero,Nat.zero_add,Function.iterate_one]
  rw [hc.1,hc.2]
  unfold Cm232.waveCommutator at he
  linarith

end CriticalCollapse.ExtOwnerA
