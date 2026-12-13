module

public import CriticalCollapse.Proofs.ExtOwnerA.TopAlgebra

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P5IMP-A3 (P51-P52-IMPROVE §2.3): the improved normal
renormalized weights, rough mixed weights and FB give the V-quadratic
mixed weights. The actual commuted derivative is integrated from its zero
bottom trace; the coefficient precedes delta and every rectangle. -/
theorem renormalized_mixed_improvement (k : ℕ) (w L C₀ Cn A : ℝ)
    (hk : 2 ≤ k) (_hw : 1 ≤ w) (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀)
    (hCn : 0 ≤ Cn) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T δ : ℝ)
      (f g alpha beta F : ℕ → ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ 1 → 0 < T → 1 < δ → δ ≤ w →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∀ j ≤ k-1, |alpha j (u,V)| ≤ L*|u|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |beta j (u,V)| ≤ L*|u|^((j:ℝ)*w))) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |f j (u,V)| ≤ Cn*V*|u|^((j:ℝ)*w+δ)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |g j (u,V)| ≤ C₀*V*|u|^(((j:ℝ)+1)*w-1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |F i (u,V)| ≤ A*V*|u|^(((i:ℝ)+1)*w+δ-1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      2*g (i+1) (u,V)+alpha 0 (u,V)*f (i+1) (u,V)+beta 1 (u,V)*g i (u,V) =
        -(∑ j ∈ Finset.Icc 1 i, (i.choose j:ℝ)*
          (alpha j (u,V)*f (i-j+1) (u,V)+beta (j+1) (u,V)*g (i-j) (u,V)))+F i (u,V)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      HasDerivWithinAt (fun v => g i (u,v)) (g (i+1) (u,V)) (Icc 0 T) V) →
    (∀ u ∈ Icc a b, ∀ i ≤ k-1, g i (u,0) = 0) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |g i (u,V)| ≤ C*V^2*|u|^(((i:ℝ)+1)*w+δ-1) := by
  let D := A+(1+(2:ℝ)^k)*L*(Cn+C₀)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D+1,by positivity,?_⟩
  intro a b T δ f g alpha beta F hab hb ha1 hT hδ hδw hc hf hg hF heq hd hz
  have hx (u : ℝ) (hu : u ∈ Icc a b) : 0 < |u| ∧ |u| ≤ 1 := by
    refine ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,?_⟩
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hderivBound : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |g (i+1) (u,V)| ≤ D*V*|u|^(((i:ℝ)+1)*w+δ-1) := by
    intro u hu V hV i hi
    let S := ∑ j ∈ Finset.Icc 1 i, (i.choose j:ℝ)
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j hj => Nat.cast_nonneg _)
    have hS : S ≤ (2:ℝ)^k := by
      calc
        _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
          · intro j hj hjnot
            exact Nat.cast_nonneg _
        _ = (2:ℝ)^i := by exact_mod_cast Nat.sum_range_choose i
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hi.trans (Nat.sub_le _ _))
    have hprod (C : ℝ) (j : ℕ) : (C*V*|u|^δ)*|u|^((j:ℝ)*w) = C*V*|u|^((j:ℝ)*w+δ) := by
      rw [mul_assoc,← Real.rpow_add (hx u hu).1]
      congr 2
      ring
    have hmixprod (j : ℕ) : (C₀*V*|u|^δ)*|u|^((j:ℝ)*w-1) = C₀*V*|u|^((j:ℝ)*w+δ-1) := by
      rw [mul_assoc,← Real.rpow_add (hx u hu).1]
      congr 2
      ring
    have hgm (j : ℕ) (hj : j ≤ i) : |g j (u,V)| ≤ C₀*V*|u|^((j:ℝ)*w+δ-1) :=
      (hg u hu V hV j (by omega)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2 (by nlinarith))
        (mul_nonneg hC₀ hV.1))
    have hh := scalar_top_residual_bound i
      (R := 2*g (i+1) (u,V)+alpha 0 (u,V)*f (i+1) (u,V)-F i (u,V))
      (fun j => f j (u,V)) (fun j => g j (u,V))
      (fun j => alpha j (u,V)) (fun j => beta j (u,V)) (hx u hu).1 hL
      (by simpa only [Nat.cast_one,one_mul] using (hc u hu V hV).2 1 (by omega) (by omega))
      (fun j hj hjk => by rw [hprod]; exact hf u hu V hV j hj (by omega))
      (fun j hj => by rw [hmixprod]; exact hgm j hj)
      (fun j hj => (hc u hu V hV).1 j ((Finset.mem_Icc.mp hj).2.trans hi))
      (fun j hj => by simpa only [Nat.cast_add,Nat.cast_one] using
        (hc u hu V hV).2 (j+1) (by omega) (by have := (Finset.mem_Icc.mp hj).2; omega))
      (by have he := heq u hu V hV i hi; linarith)
    have hwgt : (L*(C₀*V*|u|^δ)+S*L*(Cn*V*|u|^δ+C₀*V*|u|^δ))*|u|^(((i:ℝ)+1)*w-1) =
        (L*C₀+S*L*(Cn+C₀))*V*|u|^(((i:ℝ)+1)*w+δ-1) := by
      rw [show ((i:ℝ)+1)*w+δ-1 = δ+(((i:ℝ)+1)*w-1) by ring,Real.rpow_add (hx u hu).1]
      ring
    change _ ≤ (L*(C₀*V*|u|^δ)+S*L*(Cn*V*|u|^δ+C₀*V*|u|^δ))*|u|^(((i:ℝ)+1)*w-1) at hh
    rw [hwgt] at hh
    have ha : |alpha 0 (u,V)*f (i+1) (u,V)| ≤
        L*Cn*V*|u|^(((i:ℝ)+1)*w+δ-1) := by
      rw [abs_mul]
      have hα := (hc u hu V hV).1 0 (by omega)
      simp only [Nat.cast_zero,zero_mul,zero_sub] at hα
      apply (mul_le_mul hα (hf u hu V hV (i+1) (by omega) (by omega)) (abs_nonneg _) (by positivity)).trans_eq
      rw [show (L*|u|^(-1:ℝ))*(Cn*V*|u|^((↑(i+1):ℝ)*w+δ)) =
        L*Cn*V*(|u|^(-1:ℝ)*|u|^((↑(i+1):ℝ)*w+δ)) by ring,← Real.rpow_add (hx u hu).1]
      congr 2
      push_cast
      ring
    have hcoef : L*C₀+S*L*(Cn+C₀)+A+L*Cn ≤ D := by
      have hh := mul_le_mul_of_nonneg_right hS (show 0 ≤ L*(Cn+C₀) by positivity)
      dsimp only [D]
      nlinarith
    have ht := abs_sub (2*g (i+1) (u,V)+alpha 0 (u,V)*f (i+1) (u,V))
      (alpha 0 (u,V)*f (i+1) (u,V))
    rw [add_sub_cancel_right] at ht
    have ht' := abs_add_le (2*g (i+1) (u,V)+alpha 0 (u,V)*f (i+1) (u,V)-F i (u,V)) (F i (u,V))
    rw [sub_add_cancel] at ht'
    have hforce := hF u hu V hV i hi
    have hbnd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hV.1)
      (Real.rpow_nonneg (abs_nonneg u) (((i:ℝ)+1)*w+δ-1))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    nlinarith [abs_nonneg (g (i+1) (u,V))]
  intro u hu V hV i hi
  have hsub : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
  have hdb : ∀ v ∈ Icc 0 V, ‖g (i+1) (u,v)‖ ≤ D*V*|u|^(((i:ℝ)+1)*w+δ-1) := by
    intro v hv
    rw [Real.norm_eq_abs]
    exact (hderivBound u hu v (hsub hv) i hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv.2 hD) (by positivity))
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hd u hu v (hsub hv) i hi).mono hsub) hdb (convex_Icc 0 V)
    (show (0:ℝ) ∈ Icc 0 V from ⟨le_rfl,hV.1⟩) (show V ∈ Icc 0 V from ⟨hV.1,le_rfl⟩)
  rw [hz u hu i hi,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hV.1] at hh
  have hbnd : D*V*|u|^(((i:ℝ)+1)*w+δ-1)*V ≤ (D+1)*V^2*|u|^(((i:ℝ)+1)*w+δ-1) := by
    nlinarith [Real.rpow_nonneg (abs_nonneg u) (((i:ℝ)+1)*w+δ-1),sq_nonneg V]
  exact hh.trans hbnd

end CriticalCollapse.ExtOwnerA
