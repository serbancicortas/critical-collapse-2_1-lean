module

public import CriticalCollapse.Proofs.Pers259.PersistenceInputs
public import CriticalCollapse.Proofs.Pers259.RepairedJArgument

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CentreExt CextO CextO2 BdBondi
open Pers259
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-argument, open setting:
J is the full interval with one uniform level-two persistence bound chosen before the
fields. The bound is the explicit fixed-restart expression of PERS-L. Nonnegative M
and K>=1 are derived from actual source data when the constant branches are used. -/
theorem gtCtPersL_jArgument (K M a L α : ℝ) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C_P2 : ℝ, 0 ≤ C_P2 ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} = Ioo 0 a ∧
      ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C_P2 := by
  by_cases hK : 1 ≤ K
  · by_cases hM : 0 ≤ M
    · obtain ⟨ε,S,T,hε,_,hS,hT,hA,hinputs⟩ := gtCtPersL_levelTwo_on_J K M a L α hK hM ha hα
      let A₁ := 6*(S+T*(1+S))
      let A₂ := 6*(1+S+T*(1+S))
      let B := A₁*(1+M)
      let b := T*(1+M)
      let P := restartBound A₂ B b (Nat.ceil (a/ε))
      have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
      have hB : 0 ≤ B := mul_nonneg hA₁ (by linarith only [hM])
      have hb : 0 ≤ b := mul_nonneg hT (by linarith only [hM])
      have hP : 0 ≤ P := restartBound_nonneg (zero_le_one.trans hA) hB hb _
      refine ⟨P,hP,?_⟩
      intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hbnd
      have hi := hinputs Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hbnd
      have hbound : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
          truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal P := by
        intro τ hτ hfin
        simpa only [P,restartBound_eq] using hi.2.2 τ hτ hfin
      exact gtCtPersL_jArgument_of_uniformBound hΛ ha hdev hfill hbnd hd hNorm hα haR hP hbound
    · refine ⟨0,le_rfl,?_⟩
      intro Λ R d D Ω r φ _ _ _ _ _ hNorm _ _
      exact (hM (YClass.yNorm_nonneg.trans hNorm)).elim
  · refine ⟨0,le_rfl,?_⟩
    intro Λ R d D Ω r φ _ _ _ hdev _ _ _ hbnd
    exact (hK (ctxPersStep0_one_le_K hdev ha.le hbnd)).elim

/-- Graph node GT-CT-PERS-L#J-argument: the uniform
source bound also supplies top₂ finiteness at each open truncation. -/
theorem gtCtPersL_topTwo_finite {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ := by
  obtain ⟨C,_,h⟩ := gtCtPersL_jArgument K M a |Λ| α ha hα
  have hbound := (h Λ R d D Ω r φ hΛ rfl haR hdev hd hNorm hfill hb).2
  exact fun τ hτ => (hbound τ hτ).trans_lt ENNReal.ofReal_lt_top

end CriticalCollapse.Pers259.Repaired
