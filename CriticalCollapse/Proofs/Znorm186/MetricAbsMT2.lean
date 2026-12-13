module

public import CriticalCollapse.Proofs.Znorm186.MetricMT2
public import CriticalCollapse.Proofs.Znorm186.FactorsL1

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull
open GtCt14 Loc4Tame157 _root_.CriticalCollapse.Inv

/-- Graph node CTX-MT2 (453–454): the actual lapse
source has its first derivatives bounded affinely in the exact top sup norm. -/
theorem ctxMt2_lapseSource_first_abs {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) j (lapseSource Λ t₀ δ X) p| ≤
      4*k*topTripleNorm 2 (deltaJ t₀ δ) X+2*k^3 := by
  let D := deltaJ t₀ δ
  let T := topTripleNorm 2 D X
  rcases hκ with ⟨hk,hΛ,_hω0,hE,_hr1,_hr2,hw1,hφ1,_hQ,_hQ1⟩
  simp only [Real.log_exp] at hE hw1
  have hk0 : 0 ≤ k := by linarith
  have hT0 : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hφT : fieldOrderNorm 2 D X.2.2 ≤ T := by
    dsimp [T,topTripleNorm]
    linarith [fieldOrderNorm_nonneg 3 D X.1,fieldOrderNorm_nonneg 2 D X.2.1]
  have hφ2 (i j : Bool) (p) (hp : p ∈ D) : |pd D i (pd D j X.2.2) p| ≤ T :=
    (abs_foldr_pd_le_orderNorm (isCompact_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ)
      (subset_closure_interior_deltaJ t₀ hδ) hX.2.2.1 [i,j] rfl hp).trans hφT
  have hform := lapse_partials (Λ := Λ) hδ hX.2.1 hX.2.2.1
  intro j p hp
  have hf : pd D j (lapseSource Λ t₀ δ X) p =
      2*pd D false X.2.2 p*pd D j (pd D false X.2.2) p -
      2*pd D true X.2.2 p*pd D j (pd D true X.2.2) p +
      2* |Λ| *Real.exp (X.2.1 p)*pd D j X.2.1 p := by
    cases j
    · exact (hform p hp).2
    · exact (hform p hp).1
  have he : Real.exp (X.2.1 p) ≤ k := (Real.exp_le_exp.mpr (le_abs_self _)).trans (hE p hp)
  have hprod (i : Bool) : |2*pd D i X.2.2 p*pd D j (pd D i X.2.2) p| ≤ 2*k*T := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hφ1 i p hp) (by norm_num)) (hφ2 j i p hp)
      (abs_nonneg _) (by positivity)
  have hlast : |2* |Λ| *Real.exp (X.2.1 p)*pd D j X.2.1 p| ≤ 2*k^3 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_abs,abs_of_pos (Real.exp_pos _)]
    have hh := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by norm_num : (0:ℝ) ≤ 2)) he
      (Real.exp_pos _).le (by positivity)) (hw1 j p hp) (abs_nonneg _) (by positivity)
    nlinarith
  rw [hf]
  exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (by linarith [hprod false,hprod true])

/-- Graph node CTX-MT2 (453–455): the actual radius
source's second partials have the required affine top-sup bound. -/
theorem ctxMt2_radiusSource_second_abs {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    ∀ i j : Bool, ∀ p ∈ deltaJ t₀ δ, |pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (radiusSource Λ X)) p| ≤
      2*k^3*topTripleNorm 2 (deltaJ t₀ δ) X+8*k^5 := by
  let D := deltaJ t₀ δ
  let T := topTripleNorm 2 D X
  have hr0 := ctxL1_radius_value hδ hδ1 hX hκ
  rcases hκ with ⟨hk,hΛ,_hω0,hE,hr1,hr2,hw1,_hφ1,_hQ,_hQ1⟩
  simp only [Real.log_exp] at hE hw1
  have hk0 : 0 ≤ k := by linarith
  have hT0 : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hwT : fieldOrderNorm 2 D X.2.1 ≤ T := by
    dsimp [T,topTripleNorm]
    linarith [fieldOrderNorm_nonneg 3 D X.1,fieldOrderNorm_nonneg 2 D X.2.2]
  intro i j p hp
  have hw2 : |pd D i (pd D j X.2.1) p| ≤ T :=
    (abs_foldr_pd_le_orderNorm (isCompact_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ)
      (subset_closure_interior_deltaJ t₀ hδ) hX.2.1 [i,j] rfl hp).trans hwT
  have he : Real.exp (X.2.1 p) ≤ k := (Real.exp_le_exp.mpr (le_abs_self _)).trans (hE p hp)
  have ha : |2* |Λ| *Real.exp (X.2.1 p)| ≤ 2*k^2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_abs,abs_of_pos (Real.exp_pos _)]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by norm_num : (0:ℝ) ≤ 2)) he (Real.exp_pos _).le (by positivity)
    nlinarith
  have hp1 (a b : Bool) : |pd D a X.1 p*pd D b X.2.1 p| ≤ k^2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul (hr1 a p hp) (hw1 b p hp) (abs_nonneg _) hk0]
  have hp2 : |X.1 p*pd D i X.2.1 p*pd D j X.2.1 p| ≤ k^3 := by
    rw [abs_mul,abs_mul]
    have hh := mul_le_mul (mul_le_mul (hr0 p hp) (hw1 i p hp) (abs_nonneg _) hk0)
      (hw1 j p hp) (abs_nonneg _) (by positivity)
    nlinarith
  have hp3 : |X.1 p*pd D i (pd D j X.2.1) p| ≤ k*T := by
    rw [abs_mul]
    exact mul_le_mul (hr0 p hp) hw2 (abs_nonneg _) hk0
  have hinner : |pd D i (pd D j X.1) p + pd D i X.1 p*pd D j X.2.1 p +
      pd D j X.1 p*pd D i X.2.1 p + X.1 p*pd D i X.2.1 p*pd D j X.2.1 p +
      X.1 p*pd D i (pd D j X.2.1) p| ≤ k+2*k^2+k^3+k*T := by
    calc _ ≤ |pd D i (pd D j X.1) p|+|pd D i X.1 p*pd D j X.2.1 p|+
        |pd D j X.1 p*pd D i X.2.1 p|+|X.1 p*pd D i X.2.1 p*pd D j X.2.1 p|+
        |X.1 p*pd D i (pd D j X.2.1) p| := by
          repeat first | apply (abs_add_le _ _).trans | apply add_le_add | exact le_rfl
      _ ≤ _ := by linarith [hr2 i j p hp,hp1 i j,hp1 j i]
  rw [radiusSource_second Λ (uniqueDiffOn_deltaJ t₀ hδ) (hX.1.of_le (by norm_num)) hX.2.1 i j hp,abs_mul]
  have hh := mul_le_mul ha hinner (abs_nonneg _) (by positivity : 0 ≤ 2*k^2)
  have hk2 : k ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
  have hk3 : k^2 ≤ k^3 := by nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (sq_nonneg k)]
  calc _ ≤ 2*k^2*(k+2*k^2+k^3+k*T) := hh
    _ ≤ 2*k^2*(4*k^3+k*T) := by gcongr; linarith
    _ = _ := by ring

end CriticalCollapse.Znorm186
