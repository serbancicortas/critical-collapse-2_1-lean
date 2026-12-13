module

public import CriticalCollapse.Proofs.ExtOwnerA.LapseIntegral
public import CriticalCollapse.Proofs.ExtOwnerB.LapsePrimitives

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA2, commutation step
(P51-P52-IMPROVE section 4.3; source L2240–2244): the actual difference
of the i-th commuted lapse sources is the binomial sum of both scalar
cross terms and the i-th lapse difference. Mixed scalar derivatives
have order at most k, including i=k-1. -/
theorem difference_lapse_source_convolution {a b T Λ : ℝ} {k i : ℕ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hsδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hsε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hi : i ≤ k-1) {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
    let D := Icc a b ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ωδ φδ)) p-
      ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ωε φε)) p =
    -(∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
      (partialU D ((partialV D)^[j] φδ) p*((partialV D)^[i-j+1] Φ) p+
        partialU D ((partialV D)^[j] Φ) p*((partialV D)^[i-j+1] φε) p))+
      (Λ/2)*((partialV D)^[i] (fun p => Ωδ p-Ωε p)) p := by
  dsimp only
  let D := Icc a b ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  have hk := hsδ.1
  have hD := hsδ.2.1
  have hΦ (j : ℕ) (hj : j ≤ k) : EqOn ((partialV D)^[j] Φ)
      (fun p => ((partialV D)^[j] φδ) p-((partialV D)^[j] φε) p) D :=
    Cm232.normal_sub hD j (hsδ.2.2.2.2.1.of_le (by exact_mod_cast hj))
      (hsε.2.2.2.2.1.of_le (by exact_mod_cast hj))
  have hm (j : ℕ) (hj : j ≤ i) :
      partialU D ((partialV D)^[j] Φ) p =
        partialU D ((partialV D)^[j] φδ) p-partialU D ((partialV D)^[j] φε) p := by
    rw [Calc.partialU_congr (hΦ j (by omega)) hp]
    apply DoubleNull.partialU_sub (hD p hp)
    · exact (Calc.contDiffOn_iterate_partialV hD j 1
        (hsδ.2.2.2.2.1.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))).differentiableOn one_ne_zero p hp
    · exact (Calc.contDiffOn_iterate_partialV hD j 1
        (hsε.2.2.2.2.1.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))).differentiableOn one_ne_zero p hp
  have hΩ := Cm232.normal_sub hD i (hsδ.2.2.1.of_le (by exact_mod_cast (show i ≤ k by omega)))
    (hsε.2.2.1.of_le (by exact_mod_cast (show i ≤ k by omega))) hp
  rw [ExtOwnerA.lapse_source_convolution hab hT hsδ hi hp,
    ExtOwnerA.lapse_source_convolution hab hT hsε hi hp,hΩ]
  have he :
      (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (partialU D ((partialV D)^[j] φδ) p*((partialV D)^[i-j+1] φδ) p))-
      (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (partialU D ((partialV D)^[j] φε) p*((partialV D)^[i-j+1] φε) p)) =
      ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (partialU D ((partialV D)^[j] φδ) p*((partialV D)^[i-j+1] Φ) p+
          partialU D ((partialV D)^[j] Φ) p*((partialV D)^[i-j+1] φε) p) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ i := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    rw [hΦ (i-j+1) (by omega) hp,hm j hjle]
    ring
  linarith [he]

end CriticalCollapse.ExtOwnerB
