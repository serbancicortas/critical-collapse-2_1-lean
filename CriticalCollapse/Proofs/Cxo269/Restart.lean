module

public import CriticalCollapse.Proofs.Pers259.RepairedJOpen
public import CriticalCollapse.Proofs.CextO2.Monotonicity

@[expose] public section
namespace CriticalCollapse.Cxo269
open Set CentreExt CextO CextO2 BdBondi CtxGs187 Ctx202 Pers259
open scoped ENNReal

/-- Graph node GT-CT-CEXT-O,: the actual J-open
producer supplies a finite restarted triangle. We take its new triangle
with lower vertex zero and restrict it below the new finite truncation. -/
theorem ctxNear_restart_of_jOpen {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ η ε₁ : ℝ, 0 < η ∧ η ≤ τ ∧ 0 < ε₁ ∧ τ+ε₁ < a ∧
        topTwo α (rhoTDomain (centreTriangle (τ-η) (τ+ε₁)))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := by
  intro τ hτ hfin
  obtain ⟨s,hs,hfs⟩ := Pers259.Repaired.gtCtPersL_jOpen hΛ ha hdev hfill hb hd hNorm hα haR τ hτ hfin
  let ε₁ := (s-τ)/2
  have hε₁ : 0 < ε₁ := by dsimp [ε₁]; linarith only [hs.1]
  have hnew : τ+ε₁ ∈ Ioo 0 a := by
    dsimp [ε₁]
    constructor <;> linarith only [hτ.1,hs.1,hs.2]
  have hnewle : τ+ε₁ ≤ s := by dsimp [ε₁]; linarith only [hs.1]
  have hfinite : truncatedTopTwo α (τ+ε₁) Ω r φ < ⊤ :=
    (gtCtPersL_truncatedTopTwo_mono hdev hfill hnew ⟨hτ.1.trans hs.1,hs.2⟩ hnewle).trans_lt hfs
  refine ⟨τ,ε₁,hτ.1,le_rfl,hε₁,hnew.2,?_⟩
  simpa only [sub_self,truncatedTopTwo] using hfinite

end CriticalCollapse.Cxo269
