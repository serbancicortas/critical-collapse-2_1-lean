module

public import CriticalCollapse.Proofs.ExtOwnerA.FirstMixed
public import CriticalCollapse.Proofs.ExtOwnerA.MixedAlgebra
public import CriticalCollapse.Proofs.ExtOwnerA.ScalarConvolution

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2135–2144), actual scalar-solution step: the low normal scalar
weights and preliminary logarithmic radius coefficients give all lower
mixed weights. Gronwall and the finite induction are proved internally. -/
theorem scalar_mixed_absolute_of_coefficients (k : ℕ) (w L P H : ℝ)
    (hk : 2 ≤ k) (hw : 0 ≤ w) (hL : 0 ≤ L) (hP : 0 ≤ P) (hH : 0 ≤ H) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ (a b T Λ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 →
    IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ →
    (∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∀ j ≤ k-1, |partialU (Icc a b ×ˢ Icc 0 T)
        ((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) (u,V)| ≤
          L*|u|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) (u,V)| ≤
          L*|u|^((j:ℝ)*w))) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV (Icc a b ×ˢ Icc 0 T))^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, |partialU (Icc a b ×ˢ Icc 0 T) φ (u,0)| ≤ H*|u|^(-1:ℝ)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) j φ (u,V)| ≤
        Q*|u|^((j:ℝ)*w-1) := by
  let Q₀ := (H+L*P)*Real.exp L
  have hQ₀ : 0 ≤ Q₀ := by dsimp [Q₀]; positivity
  obtain ⟨Q,hQ,halg⟩ := scalar_mixed_sequence_bound (k-1) L P Q₀ hL hP hQ₀
  refine ⟨Q,hQ,?_⟩
  intro a b T Λ Ω r φ hab hb ha1 hT hT1 hs hr hcoeff hphi hbase u hu V hV
  let D := Icc a b ×ˢ Icc 0 T
  let g := fun t => partialU D φ (u,t)
  let F := fun t => Ode4.bn08PhiSource D r φ (u,t)
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
  have hx1 : |u| ≤ 1 := by
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hsub : ∀ t ∈ Icc 0 T, (u,t) ∈ D := fun t ht => ⟨hu,ht⟩
  have hgc : ContinuousOn g (Icc 0 T) :=
    (Calc.contDiffOn_partialU hs.2.1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k by omega)))).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsub
  have hFc : ContinuousOn F (Icc 0 T) :=
    (Bnc04b.auxiliarySources hs hr).1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsub
  have hsource : ∀ t ∈ Icc 0 T,
      |F t| ≤ L*P*|u|^(w-1)+L*|u|^w*|g t| := by
    intro t ht
    have he := Cm232.scalar_normalized hs hr (hsub t ht)
    have ha := (hcoeff u hu t ht).1 0 (by omega)
    have hb := (hcoeff u hu t ht).2 1 (by omega) (by omega)
    simp only [Function.iterate_zero_apply,Function.iterate_one,Nat.cast_zero,Nat.cast_one,
      zero_mul,zero_sub,one_mul] at ha hb
    have hp := hphi u hu t ht 1 (by omega) (by omega)
    simp only [Function.iterate_one,Nat.cast_one,one_mul] at hp
    have hprod : |u|^(-1:ℝ)*|u|^w = |u|^(w-1) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have hh : |2*F t| ≤ L*P*|u|^(w-1)+L*|u|^w*|g t| := by
      have he' : 2*F t = -(partialU D (fun p => Real.log (r p)) (u,t)*partialV D φ (u,t)+
          partialV D (fun p => Real.log (r p)) (u,t)*g t) := by dsimp [F,g,D]; linarith [he]
      rw [he',abs_neg]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul]
        apply (mul_le_mul ha hp (abs_nonneg _) (by positivity)).trans_eq
        rw [show (L*|u|^(-1:ℝ))*(P*|u|^w) = L*P*(|u|^(-1:ℝ)*|u|^w) by ring,hprod]
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    linarith [abs_nonneg (F t)]
  have hzero := (first_mixed_gronwall hT.le hT1 hx hx1 hw hL hP hH hgc hFc
    (fun t ht => by
      simpa only [Function.iterate_zero_apply] using
        scalar_mixed_increment hab hT hs hr (i := 0) (by omega) hu ht)
    (hbase u hu) hsource V hV).1
  let f := fun j => ((partialV D)^[j] φ) (u,V)
  let z := fun j => Cm232.mixedV (Icc a b) D j φ (u,V)
  let alpha := fun j => partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,V)
  let beta := fun j => ((partialV D)^[j] (fun p => Real.log (r p))) (u,V)
  apply halg |u| w hx f z alpha beta
  · exact hphi u hu V hV
  · exact (hcoeff u hu V hV).1
  · intro j hj hjk
    exact (hcoeff u hu V hV).2 j hj (by omega)
  · dsimp only [z]
    rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hs.2.1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k by omega))) ⟨hu,hV⟩]
    exact hzero
  · intro i hi
    have hm := Cm232.scalar_mixed ordConnected_Icc ordConnected_Icc
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
      ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩ hs hr
      (i := i) (by omega) (show (u,V) ∈ D from ⟨hu,hV⟩)
    dsimp only [f,z,alpha,beta]
    rw [hm]
    exact scalar_source_convolution hab hT hs hr (by omega) ⟨hu,hV⟩

end CriticalCollapse.ExtOwnerA
