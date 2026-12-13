module

public import CriticalCollapse.Proofs.Znorm186.FactorsL1

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull
open scoped ENNReal

/-- Graph node CTX-L1: the actual scalar source
satisfies `‖N‖_Z ≤ 8k³(1+z₁)` with linear dependence on the level-one size. -/
theorem ctxL1_scalarSource_zNorm {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    zNorm α (deltaJ t₀ δ) (scalarSource t₀ δ X) ≤ ENNReal.ofReal (8*k^3*(1+z₁)) := by
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hr2 := hκ.2.2.2.2.2.1
  have hφ1 := hκ.2.2.2.2.2.2.2.1
  have hQ0 := hκ.2.2.2.2.2.2.2.2.1
  have hR1 := ctxL1_avgRadius_first hδ (hX.1.of_le (by norm_num)) hr2
  obtain ⟨hφ,_hω,hR⟩ := ctxL1_firstFactor_zSemi hδ hα hα1 hX hz
  have hQ := (ctxL1_qExp_zSemi hδ hδ1 hα hα1 hX hκ).1
  let D := deltaJ t₀ δ
  let W := fun p => pd D false (loc4R t₀ δ X.1) p * pd D false X.2.2 p -
    pd D true (loc4R t₀ δ X.1) p * pd D true X.2.2 p
  have hWs : supNorm D W ≤ ENNReal.ofReal (2*k^2) := by
    apply supNorm_le_ofReal
    intro p hp
    have hprod (j : Bool) :
        |pd D j (loc4R t₀ δ X.1) p * pd D j X.2.2 p| ≤ k*k := by
      rw [abs_mul]
      exact mul_le_mul (hR1 j p hp) (hφ1 j p hp) (abs_nonneg _) hk0
    exact (abs_sub _ _).trans (by nlinarith [hprod false,hprod true])
  have hWp (j : Bool) : zSemi α D
      (fun p => pd D j (loc4R t₀ δ X.1) p * pd D j X.2.2 p) ≤
      ENNReal.ofReal (4*k*z₁) := by
    have h := zSemi_mul_bound hk0 hk0 (by positivity : 0 ≤ 3*z₁) hz₁
      (supNorm_le_ofReal (hR1 j)) (supNorm_le_ofReal (hφ1 j)) (hR j) (hφ j)
    convert h using 1
    congr 1
    ring
  have hW : zSemi α D W ≤ ENNReal.ofReal (8*k*z₁) := by
    refine (zSemi_sub α D _ _).trans ((add_le_add (hWp false) (hWp true)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  have hN := zSemi_mul_bound hk0 (by positivity : 0 ≤ 2*k^2)
    (by positivity : 0 ≤ 3*k) (by positivity : 0 ≤ 8*k*z₁)
    (supNorm_le_ofReal hQ0) hWs hQ hW
  have hEq : EqOn (scalarSource t₀ δ X)
      (fun p => (loc4R t₀ δ X.1 p)⁻¹ * W p) D := by
    intro p _hp
    dsimp [scalarSource,W,pd]
    ring
  have hNs : zSemi α D (scalarSource t₀ δ X) ≤
      ENNReal.ofReal (k*(8*k*z₁)+(3*k)*(2*k^2)) := by
    rw [C3Ab3Full.zSemi_congr hEq]
    exact hN
  have hN0 := supNorm_le_ofReal (ctxL1_scalarSource_sup hδ hX hκ)
  change supNorm D (scalarSource t₀ δ X) + zSemi α D (scalarSource t₀ δ X) ≤ _
  refine (add_le_add hN0 hNs).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hkk : k^2 ≤ k^3 := by nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (sq_nonneg k)]
  nlinarith [mul_nonneg hz₁ (show 0 ≤ k^3-k^2 by linarith)]

/-- Graph node CTX-L1: the actual lapse source
satisfies `‖H_ω‖_Z ≤ 10k³(1+z₁)` with linear dependence on the level-one size. -/
theorem ctxL1_lapseSource_zNorm {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    zNorm α (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) ≤ ENNReal.ofReal (10*k^3*(1+z₁)) := by
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hΛ := hκ.2.1
  have hexp := hκ.2.2.2.1
  have hφ1 := hκ.2.2.2.2.2.2.2.1
  obtain ⟨hφ,_hω,_hR⟩ := ctxL1_firstFactor_zSemi hδ hα hα1 hX hz
  have hE := (ctxL1_qExp_zSemi hδ hδ1 hα hα1 hX hκ).2
  let D := deltaJ t₀ δ
  have hsq (j : Bool) : zSemi α D (fun p => (pd D j X.2.2 p)^2) ≤
      ENNReal.ofReal (2*k*z₁) := by
    have h := zSemi_mul_bound hk0 hk0 hz₁ hz₁
      (supNorm_le_ofReal (hφ1 j)) (supNorm_le_ofReal (hφ1 j)) (hφ j) (hφ j)
    simpa only [← pow_two, show k*z₁+z₁*k = 2*k*z₁ by ring] using h
  have hE0 : supNorm D (fun p => Real.exp (X.2.1 p)) ≤ ENNReal.ofReal k := by
    apply supNorm_le_ofReal
    intro p hp
    have h := hexp p hp
    simp only [Real.log_exp] at h
    rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (le_abs_self _)).trans h
  have hCE := zSemi_const_mul_bound (α := α) (Ω := D) (2*|Λ|) hk0
    (by positivity : 0 ≤ 3*k^2) hE0 hE
  have hCE' : zSemi α D (fun p => 2*|Λ| * Real.exp (X.2.1 p)) ≤
      ENNReal.ofReal (6*k^3) := by
    refine hCE.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
    have h := mul_le_mul_of_nonneg_right hΛ (by positivity : 0 ≤ 6*k^2)
    nlinarith
  have hHs : zSemi α D (lapseSource Λ t₀ δ X) ≤ ENNReal.ofReal (4*k*z₁+6*k^3) := by
    refine (zSemi_add_le α D _ _).trans ?_
    refine (add_le_add ((zSemi_sub α D _ _).trans (add_le_add (hsq false) (hsq true))) hCE').trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  have hH0 := supNorm_le_ofReal (ctxL1_lapseSource_sup hκ)
  change supNorm D (lapseSource Λ t₀ δ X) + zSemi α D (lapseSource Λ t₀ δ X) ≤ _
  refine (add_le_add hH0 hHs).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hkk : k^2 ≤ k^3 := by nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (sq_nonneg k)]
  have hkk' : k ≤ k^3 := by nlinarith [sq_nonneg (k-1)]
  nlinarith [mul_nonneg hz₁ (show 0 ≤ k^3-k by linarith),
    mul_nonneg hz₁ (show 0 ≤ k^3 by positivity)]

end CriticalCollapse.Znorm186
