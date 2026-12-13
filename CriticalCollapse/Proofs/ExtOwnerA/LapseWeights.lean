module

public import CriticalCollapse.Proofs.ExtOwnerA.LapseBound
public import CriticalCollapse.Proofs.ExtOwnerA.MixedBounds
public import CriticalCollapse.Proofs.P5a288.Absorption

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4): the scalar coefficient
and flux weights yield the uniform I2 bound and its SM52 half-constant
consequence. Gronwall, mixed induction, the source convolution and both
integrations are proved internally; the coefficient is fixed before both
bootstrap exponents and all rectangle/epsilon choices. -/
theorem lapse_improvement_of_scalar_bounds (k : ℕ) (w Λ L P H A E : ℝ)
    (hk : 2 ≤ k) (hw : 1 ≤ w) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T δ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 → δ ≤ w →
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
      (∫ t in 0..V, |((partialV (Icc a b ×ˢ Icc 0 T))^[j] φ) (u,t)|) ≤ P*V*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, |partialU (Icc a b ×ˢ Icc 0 T) φ (u,0)| ≤ H*|u|^(-1:ℝ)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i] Ω) (u,V)| ≤ A*|u|^(((i:ℝ)+1)*w-1)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (b,0)| ≤ E*V*|b|^(((i:ℝ)+1)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ C*V*|u|^(((i:ℝ)+1)*w)) ∧
    (C*|a|^(w-δ) ≤ 1/2 →
      ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,V)-
          ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,0)| ≤
            (1/2:ℝ)*V*|u|^((i:ℝ)*w+δ)) := by
  obtain ⟨Q,hQ,hbounds⟩ := scalar_mixed_absolute_of_coefficients k w L P H hk
    (by linarith) hL hP hH
  let K := (2:ℝ)^k*(2*Q)*P+|Λ|/2*A
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨E+K+1,by positivity,?_⟩
  intro a b T δ Ω r φ hab hb ha1 hT hT1 hδ hs hr hc hphi hpure hbase hΩ hedge
  have hg := hbounds a b T Λ Ω r φ hab hb ha1 hT hT1 hs hr hc hphi hbase
  have hsource : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |∫ t in 0..V, ((partialV (Icc a b ×ˢ Icc 0 T))^[i]
        (Ode4.bn08LogSource Λ (Icc a b ×ˢ Icc 0 T) Ω φ)) (u,t)| ≤
          K*V*|u|^(((i:ℝ)+1)*w-1) := by
    intro u hu V hV i hi
    have hh := lapse_source_integral_bound hab hT hA hQ.le hs hr hi hu hV
      (abs_pos.mpr (hu.2.trans_lt hb).ne)
      (fun t ht => hΩ u hu t ⟨ht.1,ht.2.trans hV.2⟩ i hi)
      (by
        intro t ht j hj
        rw [← Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hs.2.1
          (hs.2.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k by omega))) ⟨hu,ht.1,ht.2.trans hV.2⟩]
        exact hg u hu t ⟨ht.1,ht.2.trans hV.2⟩ j (by omega))
      (fun j hj hjk => hpure u hu V hV j hj (by omega))
    apply hh.trans
    have hcoef : (2:ℝ)^i*(2*Q)*P+|Λ|/2*A ≤ K := by
      dsimp only [K]
      have hp : (2:ℝ)^i ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (hi.trans (Nat.sub_le _ _))
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (show 0 ≤ 2*Q by positivity)) hP]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hV.1) (by positivity)
  have hmain : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,0)| ≤
          (E+K+1)*V*|u|^(((i:ℝ)+1)*w) := by
    intro u hu V hV i hi
    have hh := lapse_increment_of_integrated_source hab hb hT hK hE hw hs hr hi
      (fun u hu V hV => hsource u hu V hV i hi) (fun V hV => hedge V hV i hi) u hu V hV
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : E+K ≤ E+K+1) hV.1) (by positivity))
  refine ⟨hmain,?_⟩
  intro hsmall u hu V hV i hi
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
  have hua : |u| ≤ |a| := by
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)]
    linarith [hu.1]
  have hsmallu : (E+K+1)*|u|^(w-δ) ≤ 1/2 := by
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg u) hua (by linarith)) (by positivity)).trans hsmall
  exact P5a288.p5impA2_absorption hx hV.1 hsmallu (hmain u hu V hV i hi)

end CriticalCollapse.ExtOwnerA
