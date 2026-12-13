module

public import CriticalCollapse.Proofs.ExtOwnerA.TopAlgebra
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralTransport

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P: lower renormalized
normal and mixed weights plus FB give the improved top normal weight by
the radius integrating factor, including the nonzero L1 top outgoing
value and the general radius comparability. The coefficient is chosen before delta,
all domains and fields. The derivative of the top normal jet is supplied
by the commuted wave equation, not by an extra pure derivative. -/
theorem generalized_normal_improvement (k : ℕ) (w L C₀ A R H : ℝ)
    (hk : 2 ≤ k) (hw : 1 ≤ w) (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A)
    (hR : 1 ≤ R) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T δ : ℝ) (r ru : ℝ × ℝ → ℝ)
      (f g alpha beta F : ℕ → ℝ × ℝ → ℝ),
    a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 → 0 < δ → δ ≤ w →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, |u|/R ≤ r (u,V) ∧ r (u,V) ≤ R*|u|) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      HasDerivWithinAt (fun s => r (s,V)) (ru (u,V)) (Icc a b) u) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      HasDerivWithinAt (fun s => f k (s,V)) (g k (u,V)) (Icc a b) u) →
    (∀ V ∈ Icc 0 T, |f k (b,V)| ≤ H*V*|b|^(((k:ℝ)+1)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, alpha 0 (u,V) = ru (u,V)/r (u,V)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      (∀ j ≤ k-1, |alpha j (u,V)| ≤ L*|u|^((j:ℝ)*w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |beta j (u,V)| ≤ L*|u|^((j:ℝ)*w))) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |f j (u,V)| ≤ C₀*V*|u|^(((j:ℝ)+1)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |g j (u,V)| ≤ C₀*V*|u|^(((j:ℝ)+1)*w-1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |F i (u,V)| ≤ A*V*|u|^(((i:ℝ)+1)*w+δ-1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      2*g (i+1) (u,V)+alpha 0 (u,V)*f (i+1) (u,V)+beta 1 (u,V)*g i (u,V) =
        -(∑ j ∈ Finset.Icc 1 i, (i.choose j:ℝ)*
          (alpha j (u,V)*f (i-j+1) (u,V)+beta (j+1) (u,V)*g (i-j) (u,V)))+F i (u,V)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |f j (u,V)| ≤ C*V*|u|^((j:ℝ)*w+δ) := by
  let N := ∑ j ∈ Finset.Icc 1 (k-1), ((k-1).choose j:ℝ)
  let B := (L+N*L*2)*C₀
  let K := A+B
  have hN : 0 ≤ N := Finset.sum_nonneg (fun j hj => Nat.cast_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := max C₀ (R^2*(H+K))+1
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith [le_max_left C₀ (R^2*(H+K))]
  have hKC : R^2*(H+K) ≤ C := by
    dsimp [C]; linarith [le_max_right C₀ (R^2*(H+K))]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a b T δ r ru f g alpha beta F hab hb ha1 hT hT1 hδ hδw hr hdr hdf hedge halpha hc hf hg hF heq
  have hki : k-1+1 = k := by omega
  have hkcast : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast hki
  have hx (u : ℝ) (hu : u ∈ Icc a b) : 0 < |u| ∧ |u| ≤ 1 := by
    refine ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,?_⟩
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hres : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |2*g k (u,V)+alpha 0 (u,V)*f k (u,V)| ≤ K*V*|u|^((k:ℝ)*w+δ-1) := by
    intro u hu V hV
    have hprod (j : ℕ) : (C₀*V*|u|^w)*|u|^((j:ℝ)*w) = C₀*V*|u|^(((j:ℝ)+1)*w) := by
      rw [mul_assoc,← Real.rpow_add (hx u hu).1]
      congr 2
      ring
    have hmixprod (j : ℕ) : (C₀*V*|u|^w)*|u|^((j:ℝ)*w-1) = C₀*V*|u|^(((j:ℝ)+1)*w-1) := by
      rw [mul_assoc,← Real.rpow_add (hx u hu).1]
      congr 2
      ring
    have hh := ExtOwnerA.scalar_top_residual_bound (k-1)
      (R := 2*g k (u,V)+alpha 0 (u,V)*f k (u,V)-F (k-1) (u,V))
      (fun j => f j (u,V)) (fun j => g j (u,V))
      (fun j => alpha j (u,V)) (fun j => beta j (u,V)) (hx u hu).1 hL
      (by simpa only [Nat.cast_one,one_mul] using (hc u hu V hV).2 1 (by omega) (by omega))
      (fun j hj hjk => by rw [hprod]; exact hf u hu V hV j hj hjk)
      (fun j hj => by rw [hmixprod]; exact hg u hu V hV j hj)
      (fun j hj => (hc u hu V hV).1 j (Finset.mem_Icc.mp hj).2)
      (fun j hj => by
        simpa only [Nat.cast_add,Nat.cast_one] using
          (hc u hu V hV).2 (j+1) (by omega) (by have := (Finset.mem_Icc.mp hj).2; omega))
      (by have he := heq u hu V hV (k-1) le_rfl; rw [hki] at he; linarith)
    rw [hkcast] at hh
    have hwgt : (L*(C₀*V*|u|^w)+N*L*(C₀*V*|u|^w+C₀*V*|u|^w))*|u|^((k:ℝ)*w-1) =
        B*V*|u|^(((k:ℝ)+1)*w-1) := by
      dsimp only [B]
      rw [show ((k:ℝ)+1)*w-1 = w+((k:ℝ)*w-1) by ring,Real.rpow_add (hx u hu).1]
      ring
    change _ ≤ (L*(C₀*V*|u|^w)+N*L*(C₀*V*|u|^w+C₀*V*|u|^w))*|u|^((k:ℝ)*w-1) at hh
    rw [hwgt] at hh
    have hpow := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2
      (show (k:ℝ)*w+δ-1 ≤ ((k:ℝ)+1)*w-1 by nlinarith)
    have hh' := hh.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB hV.1))
    have hF' := hF u hu V hV (k-1) le_rfl
    rw [hkcast] at hF'
    have ht := abs_add_le (2*g k (u,V)+alpha 0 (u,V)*f k (u,V)-F (k-1) (u,V)) (F (k-1) (u,V))
    rw [sub_add_cancel] at ht
    dsimp only [K]
    nlinarith
  intro u hu V hV j hj hjk
  by_cases hjtop : j = k
  · subst j
    have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
    have hq : 1 ≤ (k:ℝ)*w+δ := by
      have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hh := radius_transport_bound_general (r := fun s => r (s,V)) (g := fun s => f k (s,V))
      (dr := fun s => ru (s,V)) (dg := fun s => g k (s,V))
      (f := fun s => 2*g k (s,V)+(ru (s,V)/r (s,V))*f k (s,V))
      hu.2 hb (mul_nonneg hK hV.1) hq hR
      (fun s hs => (hdr s (hsub hs) V hV).mono hsub)
      (fun s hs => (hdf s (hsub hs) V hV).mono hsub)
      (fun s hs => (hr s (hsub hs) V hV).1) (fun s hs => (hr s (hsub hs) V hV).2)
      (fun s hs => by rw [← halpha s (hsub hs) V hV]; exact hres s (hsub hs) V hV)
      (fun s hs => rfl)
    have hbabs : |b| ≤ |u| := by
      rw [abs_of_neg hb,abs_of_neg (hu.2.trans_lt hb)]
      linarith [hu.2]
    have hedge' : |f k (b,V)| ≤ H*V*|u|^((k:ℝ)*w+δ) := by
      apply (hedge V hV).trans
      have hp₁ := Real.rpow_le_rpow (abs_nonneg b) hbabs
        (show 0 ≤ ((k:ℝ)+1)*w by positivity)
      have hp₂ := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2
        (show (k:ℝ)*w+δ ≤ ((k:ℝ)+1)*w by nlinarith)
      exact mul_le_mul_of_nonneg_left (hp₁.trans hp₂) (mul_nonneg hH hV.1)
    have hh' := hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add hedge' le_rfl) (sq_nonneg R))
    have hbound : R^2*(H*V*|u|^((k:ℝ)*w+δ)+(K*V)*|u|^((k:ℝ)*w+δ)) =
        (R^2*(H+K))*V*|u|^((k:ℝ)*w+δ) := by ring
    rw [hbound] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKC hV.1) (by positivity))
  · have hh := hf u hu V hV j hj (by omega)
    have hp := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2
      (show (j:ℝ)*w+δ ≤ ((j:ℝ)+1)*w by nlinarith)
    exact (hh.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hC₀ hV.1))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀C hV.1) (by positivity))

end CriticalCollapse.ExtOwnerD
