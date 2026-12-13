module

public import CriticalCollapse.Proofs.CextO3.ActualGlue
public import CriticalCollapse.Proofs.CextO2.FarStep

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt CextO CextO2 BdBondi
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, fixed-step recurrence algebra
: the source far-band and near-triangle estimates,
combined with the actual three-piece GLUE, give the one-step inequality.
The near bound is kept as the exact missing producer's output on this
family of developments; no regularity conclusion is assumed. -/
theorem gtCtPersL_oneStep_of_near
    (K M a L ε α C_T : ℝ) (hK : 0 < K) (hM : 0 ≤ M) (ha : 0 < a)
    (hε : 0 < ε) (hα0 : 1/2 < α) (hα1 : α < 1) (hCT : 0 ≤ C_T)
    (hnear : ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ))
      (Ω r φ : ℝ × ℝ → ℝ),
      |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      truncatedTopTwo α τ Ω r φ < ⊤ →
      topTwo α (rhoTDomain (nearTriangle ε τ))
        (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤
        ENNReal.ofReal C_T * (1 + truncatedTopTwo α (τ-ε) Ω r φ +
          topTwo α (rhoTDomain (farBand ε τ))
            (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ))) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
      ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ))
        (Ω r φ : ℝ × ℝ → ℝ),
        |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
        IsDevelopment 2 Λ R d D Ω r φ →
        YClass.MemY α R d → YClass.yNorm α R d ≤ M →
        centreTriangle 0 a \ {(a,a)} ⊆ D →
        LowerBounds K (lowerRegion a D) D Ω r φ →
        truncatedTopTwo α τ Ω r φ < ⊤ →
        truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal B +
          ENNReal.ofReal A * truncatedTopTwo α (τ-ε) Ω r φ := by
  obtain ⟨C_S,hCS,hfar⟩ :=
    ctxStrip_farTopTwo_of_previous K M a L ε α hK hM ha hε hα0 hα1
  let A := 6*(1+C_S+C_T*(1+C_S))
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [mul_nonneg hCT hCS]
  refine ⟨A,A,hA,(by linarith),?_⟩
  intro Λ R τ d D Ω r φ hL haR hτ3 hτa hdev hd hdNorm hfill hb hfin
  let T := truncatedTopTwo α (τ-ε) Ω r φ
  let S := topTwo α (rhoTDomain (farBand ε τ))
    (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ)
  let N := topTwo α (rhoTDomain (nearTriangle ε τ))
    (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ)
  have hprev : T < ⊤ :=
    (gtCtPersL_truncatedTopTwo_mono hdev hfill
      ⟨by linarith,by linarith⟩ ⟨by linarith,hτa⟩ (by linarith)).trans_lt hfin
  have hS : S ≤ ENNReal.ofReal C_S*(1+T) :=
    hfar Λ R τ d D Ω r φ hL haR hτ3 hτa hdev hd hdNorm hfill hb hprev
  have hN : N ≤ ENNReal.ofReal C_T*(1+T+S) :=
    hnear Λ R τ d D Ω r φ hL haR hτ3 hτa hdev hd hdNorm hfill hb hfin
  have hG : truncatedTopTwo α τ Ω r φ ≤ 6*(T+S+N) :=
    truncatedTopTwo_threePiece hdev hfill hα0 ⟨by linarith,hτa⟩ hε hτ3
  have hcoef : ENNReal.ofReal A =
      6*(1+ENNReal.ofReal C_S+ENNReal.ofReal C_T*(1+ENNReal.ofReal C_S)) := by
    dsimp [A]
    rw [ENNReal.ofReal_mul (by norm_num)]
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [ENNReal.ofReal_add (by norm_num) hCS, ENNReal.ofReal_mul hCT]
    rw [ENNReal.ofReal_add (by norm_num) hCS]
    norm_num
  calc
    truncatedTopTwo α τ Ω r φ ≤ 6*(T+S+N) := hG
    _ ≤ 6*(T+ENNReal.ofReal C_S*(1+T)+ENNReal.ofReal C_T*(1+T+S)) := by
      gcongr
    _ ≤ 6*(T+ENNReal.ofReal C_S*(1+T)+
      ENNReal.ofReal C_T*(1+T+ENNReal.ofReal C_S*(1+T))) := by
      gcongr
    _ ≤ 6*((1+ENNReal.ofReal C_S+ENNReal.ofReal C_T*(1+ENNReal.ofReal C_S))*(1+T)) := by
      gcongr
      calc
        T+ENNReal.ofReal C_S*(1+T)+ENNReal.ofReal C_T*(1+T+ENNReal.ofReal C_S*(1+T))
            ≤ (1+T)+ENNReal.ofReal C_S*(1+T)+ENNReal.ofReal C_T*(1+T+ENNReal.ofReal C_S*(1+T)) := by
              exact add_le_add
                (add_le_add (show T ≤ (1:ℝ≥0∞)+T from le_add_self) le_rfl) le_rfl
        _ = _ := by ring
    _ = ENNReal.ofReal A + ENNReal.ofReal A*T := by
      rw [hcoef]
      ring

end CriticalCollapse.CextO3
