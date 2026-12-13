module

public import CriticalCollapse.Proofs.ExtOwnerB.RadiusIncrement
public import CriticalCollapse.Proofs.P51x289.Restriction

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-W, analytic endpoint argument
(P51-P52-IMPROVE L154–165): A2w, PA radius increments and the low
scalar increments imply A1w on the full closed rectangle. This is an
analytic lemma: its preliminary bounds must be supplied by the node's
predecessors. The constant precedes the rectangle, epsilon and fields. -/
theorem radius_endpoint_of_preliminary (k : ℕ) (R L P Cᵣ Cₗ Cφ : ℝ)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hCᵣ : 0 ≤ Cᵣ) (hCₗ : 0 ≤ Cₗ) (hCφ : 0 ≤ Cφ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a ε T Λ w : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    0 < ε → a < -ε → 0 < T →
    let D := Icc a (-ε) ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |((partialV D)^[j] r) (u,V)| ≤ R*|u|^((j:ℝ)*w+1)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ L*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |((partialV D)^[j] r) (u,V)-((partialV D)^[j] r) (u,0)| ≤
        Cᵣ*V*|u|^(((j:ℝ)+1)*w+1)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤
        Cₗ*V*|u|^(((j:ℝ)+1)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] φ) (u,V)-((partialV D)^[j] φ) (u,0)| ≤
        Cφ*V*|u|^(((j:ℝ)+1)*w)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤
        K*V*|u|^(((i:ℝ)+2)*w+1) := by
  let B := L*R+R*P^2
  let C := fun m : ℕ =>
    (2:ℝ)^m*(L*Cᵣ+R*Cₗ)+
      (2:ℝ)^m*(R*((2:ℝ)^m*(P*Cφ+P*Cφ))+((2:ℝ)^m*P*P)*Cᵣ)
  let K := B+(∑ m ∈ Finset.range (k+1), C m)+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : ∀ m, 0 ≤ C m := by intro m; dsimp [C]; positivity
  have hsum : 0 ≤ ∑ m ∈ Finset.range (k+1), C m := Finset.sum_nonneg (fun m _ => hC m)
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro a ε T Λ w Ω r φ hε ha hT
  dsimp only
  intro hs hr hl hφ hdr hdl hdφ u hu V hV i hi
  let D := Icc a (-ε) ×ˢ Icc 0 T
  have hk := hs.1
  have hx : 0 < |u| := abs_pos.mpr (by linarith [hu.2] : u ≠ 0)
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  by_cases hi0 : i = 0
  · subst i
    have hreg : ContDiffOn ℝ 1 (partialV D r) D :=
      Calc.contDiffOn_partialV hs.2.1 (hs.2.2.2.1.of_le (by norm_cast; omega))
    have hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt
        (fun s => partialV D r (u,s)) (partialV D (partialV D r) (u,t)) (Icc 0 V) t := by
      intro t ht
      exact (Calc.hasDerivWithinAt_slice_partialV hu
        (hreg.differentiableOn one_ne_zero (u,t) ⟨hu,ht.1,ht.2.trans hV.2⟩)).mono
          (Icc_subset_Icc le_rfl hV.2)
    have hb : ∀ t ∈ Icc 0 V,
        |partialV D (partialV D r) (u,t)| ≤ B*|u|^(2*w+1) := by
      intro t ht
      have htT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hV.2⟩
      have he := normal_radius_source hs (m := 0) (by omega) (p := (u,t)) ⟨hu,htT⟩
      simp only [Function.iterate_zero_apply] at he
      have h₁ := mul_le_mul
        (by simpa only [Function.iterate_one,Nat.cast_one,one_mul] using hl u hu t htT 1 (by omega) (by omega))
        (by simpa only [Function.iterate_one,Nat.cast_one,one_mul] using hr u hu t htT 1 (by omega))
        (abs_nonneg _) (by positivity : 0 ≤ L*|u|^w)
      have hφ₁ : |partialV D φ (u,t)| ≤ P*|u|^w := by
        simpa only [Function.iterate_one,Nat.cast_one,one_mul] using hφ u hu t htT 1 (by omega) (by omega)
      have h₂ := mul_le_mul (by simpa using hr u hu t htT 0 (by omega))
        (mul_le_mul hφ₁ hφ₁ (abs_nonneg _) (by positivity : 0 ≤ P*|u|^w))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity : 0 ≤ R*|u|)
      rw [← abs_mul] at h₁
      rw [← abs_mul,← abs_mul] at h₂
      have he₁ : |u|^w*|u|^(w+1) = |u|^(2*w+1) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      have he₂ : |u| *(|u|^w*|u|^w) = |u|^(2*w+1) := by
        calc
          _ = |u|^(1:ℝ)*(|u|^w*|u|^w) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx,← Real.rpow_add hx]; congr 1; ring
      have h₁' : |partialV D (fun p => Real.log (Ω p)) (u,t)*partialV D r (u,t)| ≤
          L*R*|u|^(2*w+1) := by
        apply h₁.trans_eq
        calc
          _ = L*R*(|u|^w*|u|^(w+1)) := by ring
          _ = _ := by rw [he₁]
      have h₂' : |r (u,t)*(partialV D φ (u,t)*partialV D φ (u,t))| ≤
          R*P^2*|u|^(2*w+1) := by
        apply h₂.trans_eq
        calc
          _ = R*P^2*(|u| *(|u|^w*|u|^w)) := by ring
          _ = _ := by rw [he₂]
      have hh := (abs_sub _ _).trans (add_le_add h₁' h₂')
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using
        (show |((partialV D)^[2] r) (u,t)| ≤ B*|u|^(2*w+1) from by
          rw [he]; dsimp [B]; nlinarith [hh])
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (by simpa only [Real.norm_eq_abs] using hb) (convex_Icc 0 V)
      (show (0:ℝ) ∈ Icc 0 V from ⟨le_rfl,hV.1⟩)
      (show V ∈ Icc 0 V from ⟨hV.1,le_rfl⟩)
    simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hV.1] at hh
    simp only [Function.iterate_one,Nat.cast_zero,zero_add]
    calc
      _ ≤ B*|u|^(2*w+1)*V := hh
      _ ≤ K*V*|u|^(2*w+1) := by
        have hBK : B ≤ K := by dsimp [K]; linarith
        nlinarith [mul_le_mul_of_nonneg_right hBK
          (mul_nonneg hV.1 (Real.rpow_nonneg hx.le (2*w+1)))]
  · have him : i-1+1 = i := by omega
    have him₂ : i-1+2 = i+1 := by omega
    have hh := radius_higher_increment ordConnected_Icc
      (show (Icc (0:ℝ) T).Nontrivial from ⟨0,hz,T,⟨hT.le,le_rfl⟩,hT.ne⟩)
      hs (m := i-1) (by omega) ⟨hu,hV⟩ ⟨hu,hz⟩ hx hV.1 hP hCφ
      (fun j hj z hz' => by
        rcases (show z=(u,V) ∨ z=(u,0) from by simpa using hz') with rfl | rfl
        · exact hr u hu V hV j (by omega)
        · exact hr u hu 0 hz j (by omega))
      (fun j hj hjm z hz' => by
        rcases (show z=(u,V) ∨ z=(u,0) from by simpa using hz') with rfl | rfl
        · exact hl u hu V hV j hj (by omega)
        · exact hl u hu 0 hz j hj (by omega))
      (fun j hj hjm z hz' => by
        rcases (show z=(u,V) ∨ z=(u,0) from by simpa using hz') with rfl | rfl
        · exact hφ u hu V hV j hj (by omega)
        · exact hφ u hu 0 hz j hj (by omega))
      (fun j hj => hdr u hu V hV j (by omega))
      (fun j hj hjm => hdl u hu V hV j hj (by omega))
      (fun j hj hjm => hdφ u hu V hV j hj (by omega))
    have hcast : ((i-1:ℕ):ℝ)+3 = (i:ℝ)+2 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
    rw [him₂,hcast] at hh
    have hCK : C (i-1) ≤ K := by
      have hm := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (k+1)) => hC j)
        (show i-1 ∈ Finset.range (k+1) by simp only [Finset.mem_range]; omega)
      dsimp [K]; linarith
    exact hh.trans (by
      change C (i-1)*V*|u|^(((i:ℝ)+2)*w+1) ≤ _
      gcongr
      exact hV.1)

end CriticalCollapse.ExtOwnerB
