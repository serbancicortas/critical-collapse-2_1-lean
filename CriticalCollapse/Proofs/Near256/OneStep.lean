module

public import CriticalCollapse.Proofs.Near256.OneGlue
public import CriticalCollapse.Proofs.CtxStrip190.Strip

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CextO3 CtxGs187 BdBondi
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, clean
far-coefficient collection at level one. -/
theorem ctxPers_one_far_coefficient {M C : ℝ} {T : ℝ≥0∞} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ENNReal.ofReal C*(1+ENNReal.ofReal M+T) ≤ ENNReal.ofReal (C*(1+M))*(1+T) := by
  rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add zero_le_one hM,ENNReal.ofReal_one]
  rw [mul_assoc]
  apply mul_le_mul_right
  calc 1+ENNReal.ofReal M+T ≤ 1+ENNReal.ofReal M+T+ENNReal.ofReal M*T := le_self_add
    _ = _ := by ring

/-- Graph node GT-CT-PERS-L, clean
level-one recurrence algebra from the proved near/far/GLUE estimates. -/
theorem ctxPers_one_recurrence {C D : ℝ} {T S N U : ℝ≥0∞}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hS : S ≤ ENNReal.ofReal C*(1+T))
    (hN : N ≤ ENNReal.ofReal D*(1+T+S)) (hU : U ≤ 18*(T+S+N)) :
    U ≤ ENNReal.ofReal (18*(1+C+D*(1+C)))+
      ENNReal.ofReal (18*(1+C+D*(1+C)))*T := by
  have he : ENNReal.ofReal (18*(1+C+D*(1+C))) =
      18*(1+ENNReal.ofReal C+ENNReal.ofReal D*(1+ENNReal.ofReal C)) := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add zero_le_one hC,ENNReal.ofReal_mul hD,
      ENNReal.ofReal_add zero_le_one hC,ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  calc U ≤ 18*(T+S+N) := hU
    _ ≤ 18*(T+ENNReal.ofReal C*(1+T)+ENNReal.ofReal D*(1+T+ENNReal.ofReal C*(1+T))) :=
      mul_le_mul_right (add_le_add (add_le_add le_rfl hS)
        (hN.trans (mul_le_mul_right (add_le_add le_rfl hS) _))) _
    _ ≤ 18*((1+T)+ENNReal.ofReal C*(1+T)+ENNReal.ofReal D*(1+T+ENNReal.ofReal C*(1+T))) := by gcongr; exact le_add_self
    _ = _ := by rw [he]; ring

/-- Graph node GT-CT-PERS-L, level-one
one-step producer conditional only on the exact CTX-NEAR output at the
fixed admissible width. STRIP and actual model-chart GLUE are discharged. -/
theorem ctxPers_oneStep_of_near (K M a L ε α C_T : ℝ)
    (hK : 0 < K) (hM : 0 ≤ M) (ha : 0 < a) (hε : 0 < ε) (hεa : ε ≤ a/3)
    (hα : 1/2 < α ∧ α < 1) (hCT : 0 ≤ C_T)
    (hnear : ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      modelTopOne α (nearTriangle ε τ) Ω r φ ≤ ENNReal.ofReal C_T *
        (1+truncatedTopOne α (τ-ε) Ω r φ+modelTopOne α (farBand ε τ) Ω r φ)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal A+ENNReal.ofReal A*truncatedTopOne α (τ-ε) Ω r φ := by
  obtain ⟨C₁,C₂,hC₁,-,hfar⟩ := CtxStrip190.ctxStrip K M a L ε α hK ha hε hεa hα.1 hα.2
  let C := C₁*(1+M)
  have hC : 0 ≤ C := mul_nonneg hC₁.le (by linarith only [hM])
  let A := 18*(1+C+C_T*(1+C))
  have hA : 1 ≤ A := by dsimp [A]; nlinarith only [hC,mul_nonneg hCT (show 0 ≤ 1+C by linarith only [hC])]
  refine ⟨A,hA,?_⟩
  intro Λ R τ d D Ω r φ hΛ hL haR hτ hτa hdev hd hNorm hfill hb
  have hS := (hfar Λ R τ d D Ω r φ hL haR hτ hτa hdev hd hNorm hfill hb).1
  have hS' := hS.trans (ctxPers_one_far_coefficient hM hC₁.le)
  have hN := hnear Λ R τ d D Ω r φ hΛ hL haR hτ hτa hdev hd hNorm hfill hb
  have hG := truncatedTopOne_threePiece hdev hfill hα.1 ⟨by linarith only [hε,hτ],hτa⟩ hε hτ
  exact ctxPers_one_recurrence hC hCT hS' hN hG

end CriticalCollapse.Near256
