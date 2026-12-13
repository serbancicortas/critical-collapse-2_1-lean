module

public import CriticalCollapse.Proofs.ExtOwnerA.MixedBounds
public import CriticalCollapse.Proofs.ExtOwnerA.IntegratedSource

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2135–2144), analytic assembly: the actual wave equation and the
preliminary logarithmic coefficients, low scalar weights, outgoing L1
flux weights and bottom zeroth mixed datum imply every mixed increment.
No commuted source or integrated transport estimate is assumed. -/
theorem scalar_mixed_increments_of_coefficients (k : ℕ) (w L P H : ℝ)
    (hk : 2 ≤ k) (hw : 0 ≤ w) (hL : 0 ≤ L) (hP : 0 ≤ P) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T Λ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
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
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (∫ t in 0..V, |((partialV (Icc a b ×ˢ Icc 0 T))^[j] φ) (u,t)|) ≤
        P*V*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, |partialU (Icc a b ×ˢ Icc 0 T) φ (u,0)| ≤ H*|u|^(-1:ℝ)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (u,V)-
        partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (u,0)| ≤
          C*V*|u|^(((i:ℝ)+1)*w-1) := by
  obtain ⟨Q,hQ,hbound⟩ := scalar_mixed_absolute_of_coefficients k w L P H hk hw hL hP hH
  let C := (2:ℝ)^k*L*(P+Q)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro a b T Λ Ω r φ hab hb ha1 hT hT1 hs hr hc hp hpi hbase
  have hg := hbound a b T Λ Ω r φ hab hb ha1 hT hT1 hs hr hc hp hbase
  intro u hu V hV i hi
  let D := Icc a b ×ˢ Icc 0 T
  have hsub : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
  have hF : ContinuousOn (fun t => ((partialV D)^[i]
      (Ode4.bn08PhiSource D r φ)) (u,t)) (Icc 0 V) :=
    (Calc.contDiffOn_iterate_partialV hs.2.1 i 0
      ((Bnc04b.auxiliarySources hs hr).1.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hu,hsub ht⟩)
  rw [scalar_mixed_increment hab hT hs hr (by omega) hu hV]
  have hh := integrated_scalar_source_bound i
    (fun t => ((partialV D)^[i] (Ode4.bn08PhiSource D r φ)) (u,t))
    (fun j t => ((partialV D)^[j] φ) (u,t))
    (fun j t => Cm232.mixedV (Icc a b) D j φ (u,t))
    (fun j t => partialU D ((partialV D)^[j] (fun p => Real.log (r p))) (u,t))
    (fun j t => ((partialV D)^[j] (fun p => Real.log (r p))) (u,t))
    (abs_pos.mpr (hu.2.trans_lt hb).ne) hL hQ.le hV.1 hF
    (fun j _hj hjk => (Calc.contDiffOn_iterate_partialV hs.2.1 j 0
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hu,hsub ht⟩))
    (fun t ht j hj => (hc u hu t (hsub ht)).1 j (by omega))
    (fun t ht j hj hjk => (hc u hu t (hsub ht)).2 j hj (by omega))
    (fun j hj hjk => hpi u hu V hV j hj (by omega))
    (fun t ht j hj => hg u hu t (hsub ht) j (by omega))
    (fun t ht => scalar_source_convolution hab hT hs hr (by omega) ⟨hu,hsub ht⟩)
  apply hh.trans
  have hcoef : (2:ℝ)^i*L*(P+Q) ≤ C := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hi.trans (Nat.sub_le _ _))) hL)
      (show 0 ≤ P+Q by positivity)
    dsimp only [C]
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hV.1) (by positivity)

end CriticalCollapse.ExtOwnerA
