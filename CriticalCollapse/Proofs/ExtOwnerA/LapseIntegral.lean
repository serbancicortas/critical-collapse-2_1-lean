module

public import CriticalCollapse.Proofs.ExtOwnerA.MixedIntegral

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4, (2.4.1)):
the actual auxiliary log lapse obeys the full commuted rectangle identity
through i=k-1, using only the source classical regularity. -/
theorem lapse_rectangle_identity {a b T Λ : ℝ} {k i : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hi : i+1 ≤ k)
    {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) :
    ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,V)-
      ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,0) =
    ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (b,V)-
      ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (b,0)-
      ∫ s in u..b, ∫ t in 0..V,
        ((partialV (Icc a b ×ˢ Icc 0 T))^[i]
          (Ode4.bn08LogSource Λ (Icc a b ×ˢ Icc 0 T) Ω φ)) (s,t) := by
  obtain ⟨_,hL,_,_,heL,_⟩ := Bnc04b.auxiliarySources hs hr
  exact rectangle_source_identity hab hT hs.1
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')) hL heL hi hu hV

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4): the complete binomial
formula for each commuted actual log-lapse source. Every scalar mixed
jet on the right has order at most k, including i=k-1. -/
theorem lapse_source_convolution {a b T Λ : ℝ} {k i : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hi : i ≤ k-1) {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
    ((partialV (Icc a b ×ˢ Icc 0 T))^[i]
      (Ode4.bn08LogSource Λ (Icc a b ×ˢ Icc 0 T) Ω φ)) p =
      -(∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[j] φ) p *
          ((partialV (Icc a b ×ˢ Icc 0 T))^[i-j+1] φ) p))+
      (Λ/2)*((partialV (Icc a b ×ˢ Icc 0 T))^[i] Ω) p := by
  let D := Icc a b ×ˢ Icc 0 T
  have hk := hs.1
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hcl := Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc hIn hJn
  have hu : ContDiffOn ℝ i (partialU D φ) D :=
    Calc.contDiffOn_partialU hs.2.1 (hs.2.2.2.2.1.of_le (by exact_mod_cast (show i+1 ≤ k by omega)))
  have hv : ContDiffOn ℝ i (partialV D φ) D :=
    Calc.contDiffOn_partialV hs.2.1 (hs.2.2.2.2.1.of_le (by exact_mod_cast (show i+1 ≤ k by omega)))
  have hΩ : ContDiffOn ℝ i Ω D := hs.2.2.1.of_le (by exact_mod_cast (show i ≤ k by omega))
  have he : EqOn (Ode4.bn08LogSource Λ D Ω φ)
      (fun p => -1*(partialU D φ p*partialV D φ p)+(Λ/2)*Ω p) D := by
    intro p _
    dsimp [Ode4.bn08LogSource]
    ring
  rw [Calc.iterate_partialV_congr i he hp,
    Bnc04b.auxiliaryNormal_add hs.2.1 i (contDiffOn_const.mul (hu.mul hv))
      (contDiffOn_const.mul hΩ) p hp,
    Bnc04b.auxiliaryNormal_const_mul hs.2.1 i (-1) (hu.mul hv) p hp,
    Bnc04b.auxiliaryNormal_const_mul hs.2.1 i (Λ/2) hΩ p hp,
    Bnc04b.auxiliaryNormal_product ordConnected_Icc hJn hs.2.1 hu hv hp]
  simp only [neg_mul,one_mul]
  congr 2
  unfold Bnc04b.auxiliaryJetProduct
  apply Finset.sum_congr rfl
  intro j hj
  have hjle : j ≤ i := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  dsimp only [D]
  rw [Calc.iterate_partialV_partialU_comm hs.2.1 hcl j
    (hs.2.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k by omega))) hp,
    ← Function.iterate_succ_apply]
  ring

end CriticalCollapse.ExtOwnerA
