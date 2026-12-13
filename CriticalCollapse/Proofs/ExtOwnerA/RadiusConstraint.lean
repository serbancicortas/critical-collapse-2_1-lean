module

public import CriticalCollapse.Proofs.Cm232.ScalarWave
public import CriticalCollapse.Proofs.ExtOwnerA.VerticalProduct

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P5IMP-A1 (P51-P52-IMPROVE §2.5): the complete commuted
Ray-v identity for the top radius jet, including both nested Leibniz sums.
All factors on the right are lower-order radius, lapse and scalar jets. -/
theorem radius_constraint_jet {T Λ u V : ℝ} {D : Set (ℝ × ℝ)} {k n : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (htrace : ∀ v ∈ Icc 0 T, (u,v) ∈ D) (hV : V ∈ Icc 0 T)
    (hn : n+2 ≤ k) :
    ((partialV D)^[n+2] r) (u,V) =
      (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
        ((partialV D)^[j+1] (fun p => Real.log (Ω p))) (u,V) *
        ((partialV D)^[n-j+1] r) (u,V))-
      ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*((partialV D)^[j] r) (u,V) *
        (∑ l ∈ Finset.range (n-j+1), ((n-j).choose l:ℝ)*
          ((partialV D)^[l+1] φ) (u,V) *
          ((partialV D)^[n-j-l+1] φ) (u,V)) := by
  let p : ℝ × ℝ := (u,V)
  have hp : p ∈ D := htrace V hV
  let logΩ := fun p => Real.log (Ω p)
  have hl : ContDiffOn ℝ n (partialV D logΩ) D :=
    Calc.contDiffOn_partialV hs.2.1 ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le
      (by exact_mod_cast (show n+1 ≤ k by omega)))
  have hr : ContDiffOn ℝ n (partialV D r) D :=
    Calc.contDiffOn_partialV hs.2.1 (hs.2.2.2.1.of_le (by exact_mod_cast (show n+1 ≤ k+1 by omega)))
  have hφ : ContDiffOn ℝ n (partialV D φ) D :=
    Calc.contDiffOn_partialV hs.2.1 (hs.2.2.2.2.1.of_le (by exact_mod_cast (show n+1 ≤ k by omega)))
  have hr₀ : ContDiffOn ℝ n r D := hs.2.2.2.1.of_le (by exact_mod_cast (show n ≤ k+1 by omega))
  have he : EqOn (partialV D (partialV D r))
      (fun p => partialV D logΩ p*partialV D r p+(-1)*(r p*(partialV D φ p*partialV D φ p))) D := by
    intro p hp
    have hh := Bnc04b.auxiliaryRadius_constraint hs hp
    dsimp only [logΩ]
    nlinarith [hh]
  have hshift : ((partialV D)^[n+2] r) (u,V) = ((partialV D)^[n] (partialV D (partialV D r))) p := by
    rw [Function.iterate_add_apply]
    rfl
  rw [hshift,Calc.iterate_partialV_congr n he hp,
    Bnc04b.auxiliaryNormal_add hs.2.1 n (hl.mul hr) (contDiffOn_const.mul (hr₀.mul (hφ.mul hφ))) p hp,
    Bnc04b.auxiliaryNormal_const_mul hs.2.1 n (-1) (hr₀.mul (hφ.mul hφ)) p hp,
    normal_product_on_vertical_trace hs.2.1 (uniqueDiffOn_Icc hT) htrace hV hl hr,
    normal_product_on_vertical_trace hs.2.1 (uniqueDiffOn_Icc hT) htrace hV hr₀ (hφ.mul hφ)]
  simp only [neg_mul,one_mul,← sub_eq_add_neg]
  congr 1
  unfold Bnc04b.auxiliaryJetProduct
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  dsimp only
  rw [normal_product_on_vertical_trace hs.2.1 (uniqueDiffOn_Icc hT) htrace hV
    (hφ.of_le (by exact_mod_cast Nat.sub_le n j))
    (hφ.of_le (by exact_mod_cast Nat.sub_le n j))]
  unfold Bnc04b.auxiliaryJetProduct
  rfl

end CriticalCollapse.ExtOwnerA
