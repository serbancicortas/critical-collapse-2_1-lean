module

public import CriticalCollapse.Proofs.CtxSmall3.L1AvgSemi

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt DoubleNull Loc4b Loc4 SmallSet2 CtxSmall CtxSmall2 ZClass
open scoped ENNReal

/-- Graph node CTX-L1: the actual radius
source has first within-triangle derivative size at most `4k⁴`.
The radius value bound uses its centre factorization. -/
theorem ctxL1_radiusSource_first {Λ t₀ δ k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j (radiusSource Λ X) p| ≤ 4*k^4 := by
  have hrval := ctxL1_radius_value hδ hδ1 hX hκ
  rcases hκ with ⟨hk,hΛ,_hω0,hexp,hr1,_hr2,hω1,_hφ1,_hQ0,_hQ1⟩
  have hK2 : k ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
  intro j p hp
  have hrp := hrval p hp
  have hrj := hr1 j p hp
  have hωj := hω1 j p hp
  simp only [Real.log_exp] at hωj
  have he : Real.exp (X.2.1 p) ≤ k := by
    have hh := hexp p hp
    simp only [Real.log_exp] at hh
    exact (Real.exp_le_exp.mpr (le_abs_self _)).trans hh
  let e : ℝ × ℝ := if j then (1,0) else (0,1)
  have hrad : |dirD (deltaJ t₀ δ) e X.1 p| ≤ k := by
    cases j <;> simpa [e,pd,partialU_eq_dirD,partialV_eq_dirD] using hrj
  have hlap : |dirD (deltaJ t₀ δ) e X.2.1 p| ≤ k := by
    cases j <;> simpa [e,pd,partialU_eq_dirD,partialV_eq_dirD] using hωj
  have hterm : |dirD (deltaJ t₀ δ) e X.1 p +
      X.1 p * dirD (deltaJ t₀ δ) e X.2.1 p| ≤ 2*k^2 := by
    calc
      |dirD (deltaJ t₀ δ) e X.1 p +
          X.1 p * dirD (deltaJ t₀ δ) e X.2.1 p| ≤
          |dirD (deltaJ t₀ δ) e X.1 p| +
          |X.1 p| * |dirD (deltaJ t₀ δ) e X.2.1 p| := by
            rw [← abs_mul]
            exact abs_add_le _ _
      _ ≤ k + k*k := by gcongr
      _ ≤ 2*k^2 := by nlinarith
  have hpre : 2 * |Λ| * Real.exp (X.2.1 p) ≤ 2*k^2 := by
    have hh := mul_le_mul hΛ he (Real.exp_nonneg _) (by linarith : 0 ≤ k)
    nlinarith
  have hmul := mul_le_mul hpre hterm (abs_nonneg _)
    (by positivity : 0 ≤ 2*k^2)
  have hsrc := gtCt14Uniqueness_radiusSourceDerivative hδ hX e hp
  have hpd : pd (deltaJ t₀ δ) j (radiusSource Λ X) p =
      dirD (deltaJ t₀ δ) e (radiusSource Λ X) p := by
    cases j <;> rfl
  rw [hpd,hsrc]
  simp only [abs_mul,abs_abs,abs_of_pos (Real.exp_pos _),
    show |(2:ℝ)| = 2 by norm_num]
  nlinarith

/-- The radius source's weighted Z seminorm has the small-width gain
used in CTX-L1. -/
theorem ctxL1_radiusSource_zSemi {Λ t₀ δ α k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zSemi α (deltaJ t₀ δ) (radiusSource Λ X) ≤
      ENNReal.ofReal (12*k^4*δ^(1-(α-1/2))) := by
  have hreg : ContDiffOn ℝ 1 (radiusSource Λ X) (deltaJ t₀ δ) :=
    (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp).mul
      (hX.1.of_le (by norm_num))
  have hfirst := ctxL1_radiusSource_first hδ hδ1 hX hκ
  have hsize := ctxL1_c1Semi_le hfirst
  have hZ := (c3xZ1_lipschitz t₀ δ α hδ hδ1 hα hα1
    (radiusSource Λ X) hreg).1
  calc
    zSemi α (deltaJ t₀ δ) (radiusSource Λ X) ≤
        ENNReal.ofReal (3*δ^(1-(α-1/2))) *
          c1Semi (deltaJ t₀ δ) (radiusSource Λ X) := hZ
    _ ≤ ENNReal.ofReal (3*δ^(1-(α-1/2))) * ENNReal.ofReal (4*k^4) := by
      gcongr
    _ = ENNReal.ofReal (12*k^4*δ^(1-(α-1/2))) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*δ^(1-(α-1/2)))]
      congr 1
      ring

end CriticalCollapse.CtxSmall3
