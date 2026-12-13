module

public import CriticalCollapse.Proofs.Znorm186.FactorsL1

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull

/-- Graph node CTX-MT2: the first reciprocal-radius
partial is an actual lower-order Z factor, with bound `16k²(k+3z₁) ≤ ℓ`.
This uses the within-domain inverse rule and the landed average estimates. -/
theorem ctxMt2_quotientFirst_lowerFactors {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    ∀ j : Bool,
      zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹)) ≤
        ENNReal.ofReal (16*k^2*(k+3*z₁)) ∧
      zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹)) ≤
        ENNReal.ofReal (mt2Ell k z₁) := by
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨hR,_hfac,hRpos⟩ := ctxRepr_radiusFactor hδ hX
  have nQ := ctxL1_quotient_zNorm hδ hδ1 hα hα1 hX hκ
  have nQQ := zNorm_mul_bound (by positivity : 0 ≤ 4*k) nQ nQ
  have nR := ctxL1_avgRadius_first_zNorm hδ hα hα1 hX hκ hz
  have heq : ENNReal.ofReal k+3*ENNReal.ofReal z₁ = ENNReal.ofReal (k+3*z₁) := by
    rw [show (3:ENNReal) = ENNReal.ofReal (3:ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hk0 (by positivity)]
  intro j
  have hn := zNorm_mul_bound (by positivity : 0 ≤ (4*k)*(4*k)) nQQ (by rw [← heq]; exact nR j)
  have hneg := zNorm_const_mul_bound (α := α) (Ω := deltaJ t₀ δ) (-1) hn
  have hder := GC3.pd_inv hD (hR.differentiableOn (by norm_num))
    (fun p hp => (hRpos p hp).ne') j
  have hEq : EqOn (pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹))
      (fun p => (-1)*(((loc4R t₀ δ X.1 p)⁻¹*(loc4R t₀ δ X.1 p)⁻¹)*
        pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1) p)) (deltaJ t₀ δ) := by
    intro p hp
    rw [hder hp]
    ring
  have hbound : zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹)) ≤
      ENNReal.ofReal (16*k^2*(k+3*z₁)) := by
    rw [zNorm_congr hEq]
    have hreal : |(-1:ℝ)| *((4*k)*(4*k)*(k+3*z₁)) = 16*k^2*(k+3*z₁) := by
      rw [abs_neg,abs_one,one_mul]
      ring
    simpa only [hreal] using hneg
  refine ⟨hbound,hbound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  dsimp [mt2Ell]
  have hkk : k^2 ≤ k^3 := by nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith) (sq_nonneg k)]
  nlinarith [mul_nonneg hz₁ (show 0 ≤ k^3-k^2 by linarith),mul_nonneg hz₁ (pow_nonneg hk0 3)]

end CriticalCollapse.Znorm186
