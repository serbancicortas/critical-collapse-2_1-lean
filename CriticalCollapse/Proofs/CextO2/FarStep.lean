module

public import CriticalCollapse.Proofs.CextO2.EdgeData

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi CextO CtxHol ZClass
open scoped ENNReal

/-- Graph node CTX-STRIP, fixed-data level-two intermediate
: all actual edge inputs and landed HOL are discharged.
The coefficient is fixed before the fields and tau. Its permitted M dependence
makes this suitable for persistence, but does not assert the sharper linear-M
CTX-STRIP contract or the level-one clause of that node. -/
theorem ctxStrip_farTopTwo_of_previous (K M a L ε α : ℝ)
    (hK : 0 < K) (hM : 0 ≤ M) (ha : 0 < a) (hε : 0 < ε)
    (hα0 : 1/2 < α) (hα1 : α < 1) :
    ∃ C_S : ℝ, 0 ≤ C_S ∧
    ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      truncatedTopTwo α (τ-ε) Ω r φ < ⊤ →
      topTwo α (rhoTDomain (farBand ε τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
        (pullbackRhoT r) (pullbackRhoT φ) ≤
          ENNReal.ofReal C_S*(1+truncatedTopTwo α (τ-ε) Ω r φ) := by
  obtain ⟨C_H,hCH,hfar⟩ := ctxStrip_farTopTwo K a L ε hK ha.le hε
  let F := (ε/2)^(-(1/2:ℝ))+4*(ε/2)^(-α)
  let H₀ := F*M/4*(1/2:ℝ)^α
  let W := coneHolderCoefficient K M a α (α-1/2) ε
  let S₀ := M/4+(K^2+a*K*M/2)
  let E₀ := H₀+W
  let A := 1+S₀+E₀+3+(F+2)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀]; positivity
  have hW : 0 ≤ W := by dsimp [W,coneHolderCoefficient]; positivity
  have hS₀ : 0 ≤ S₀ := by dsimp [S₀]; positivity
  have hE₀ : 0 ≤ E₀ := add_nonneg hH₀ hW
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C_H*A,mul_nonneg hCH hA,?_⟩
  intro Λ R τ d D Ω r φ hL haR hτε hτa hdev hd hNorm hfill hb hfin
  let C := (truncatedTopTwo α (τ-ε) Ω r φ).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have he : ENNReal.ofReal C = truncatedTopTwo α (τ-ε) Ω r φ := ENNReal.ofReal_toReal hfin.ne
  have hTop : truncatedTopTwo α (τ-ε) Ω r φ ≤ ENNReal.ofReal C := le_of_eq he.symm
  obtain ⟨hS,hE⟩ := ctxStrip_farEdgeBounds hdev hfill hb hd hNorm hα0 hα1 hM hC hε hτε hτa haR hTop
  have hS' : edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ ≤ ENNReal.ofReal (3*C+S₀) := by
    simpa only [S₀,add_assoc] using hS
  have hE' : edgeTwo α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ ≤ ENNReal.ofReal ((F+2)*C+E₀) := by
    simpa only [E₀,H₀,F,W,add_assoc] using hE
  have hbnd : 1+(3*C+S₀)+((F+2)*C+E₀) ≤ A*(1+C) := by
    dsimp only [A]
    nlinarith [mul_nonneg hS₀ hC,mul_nonneg hE₀ hC,mul_nonneg hF hC]
  have hEdges : 1+edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ+
      edgeTwo α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ ≤ ENNReal.ofReal A*(1+ENNReal.ofReal C) := by
    calc _ ≤ 1+ENNReal.ofReal (3*C+S₀)+ENNReal.ofReal ((F+2)*C+E₀) := add_le_add (add_le_add le_rfl hS') hE'
         _ = ENNReal.ofReal (1+(3*C+S₀)+((F+2)*C+E₀)) := by
           rw [← ENNReal.ofReal_one]
           repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
         _ ≤ ENNReal.ofReal (A*(1+C)) := ENNReal.ofReal_le_ofReal hbnd
         _ = _ := by rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_add (by norm_num) hC,ENNReal.ofReal_one]
  calc _ ≤ ENNReal.ofReal C_H*(1+edgeTwoSup 0 (τ-3*ε) (τ-2*ε) τ Ω r φ+
        edgeTwo α 0 (τ-3*ε) (τ-2*ε) τ Ω r φ) :=
          hfar Λ R α τ d D Ω r φ hL hα0 hα1 hτε hτa hdev hfill hb
       _ ≤ ENNReal.ofReal C_H*(ENNReal.ofReal A*(1+ENNReal.ofReal C)) :=
         mul_le_mul_of_nonneg_left hEdges (by positivity)
       _ = _ := by rw [ENNReal.ofReal_mul hCH,← he]; ring

end CriticalCollapse.CextO2
