module

public import CriticalCollapse.Proofs.Pers259.RepairedPersistence
public import CriticalCollapse.Proofs.Pers259.LevelOne
public import CriticalCollapse.Proofs.Pers259.SourceStep

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CentreExt CextO CextO2 BdBondi
open Pers259
open scoped ENNReal

/-- Graph node GT-CT-PERS-L: at both levels,
the exact source coefficients give the one-step inequality, including the base endpoint,
and the literal fixed-restart Gronwall expression bounds every open truncation. All widths
and constants precede the development, fields and truncation time. The level-two finiteness
condition is discharged by the qualitative J-argument. -/
theorem gtCtPersL (K M a L α : ℝ) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ ε₁ S₁ T₁ ε₂ S₂ T₂ : ℝ,
      0 < ε₁ ∧ 3*ε₁ ≤ a ∧ 0 ≤ S₁ ∧ 0 ≤ T₁ ∧
      0 < ε₂ ∧ 3*ε₂ ≤ a ∧ 0 ≤ S₂ ∧ 0 ≤ T₂ ∧
      let A₁₁ := 6*(S₁+T₁*(1+S₁))
      let A₂₁ := 6*(1+S₁+T₁*(1+S₁))
      let A₁₂ := 6*(S₂+T₂*(1+S₂))
      let A₂₂ := 6*(1+S₂+T₂*(1+S₂))
      ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
        YClass.MemY α R d → YClass.yNorm α R d ≤ M →
        centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
        (∀ τ ∈ Ioo 0 a, 3*ε₁ ≤ τ → truncatedTopOne α τ Ω r φ ≤
          ENNReal.ofReal (A₁₁*(1+M))+ENNReal.ofReal A₂₁*truncatedTopOne α (τ-ε₁) Ω r φ) ∧
        (∀ τ ∈ Ioo 0 a, truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal
          (A₂₁^(Nat.ceil (a/ε₁))*(T₁*(1+M))+
            (A₁₁*(1+M))*∑ j ∈ Finset.range (Nat.ceil (a/ε₁)), A₂₁^j)) ∧
        (∀ τ ∈ Ioo 0 a, 3*ε₂ ≤ τ → truncatedTopTwo α τ Ω r φ ≤
          ENNReal.ofReal (A₁₂*(1+M))+ENNReal.ofReal A₂₂*truncatedTopTwo α (τ-ε₂) Ω r φ) ∧
        (∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal
          (A₂₂^(Nat.ceil (a/ε₂))*(T₂*(1+M))+
            (A₁₂*(1+M))*∑ j ∈ Finset.range (Nat.ceil (a/ε₂)), A₂₂^j)) := by
  by_cases hv : 1 ≤ K ∧ 0 ≤ M
  · obtain ⟨ε₁,S₁,T₁,hε₁,hε₁a,hS₁,hT₁,_,hOne⟩ := gtCtPersL_levelOne K M a L α hv.1 hv.2 ha hα
    obtain ⟨ε₂,S₂,T₂,hε₂,hε₂a,hS₂,hT₂,_,hTwo⟩ := gtCtPersL_levelTwo_on_J K M a L α hv.1 hv.2 ha hα
    refine ⟨ε₁,S₁,T₁,ε₂,S₂,T₂,hε₁,hε₁a,hS₁,hT₁,hε₂,hε₂a,hS₂,hT₂,?_⟩
    dsimp only
    intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
    have h1 := hOne Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
    have h2 := hTwo Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
    have hfin := gtCtPersL_topTwo_finite hΛ ha hdev hfill hb hd hNorm hα haR
    refine ⟨gtCtPersL_sourceStep_of_base_step hv.2 hS₁ hT₁ h1.1 h1.2.1,h1.2.2,?_,?_⟩
    · exact gtCtPersL_sourceStep_of_base_step hv.2 hS₂ hT₂
        (fun τ hτ hτ3 => h2.1 τ hτ hτ3 (hfin τ hτ))
        (fun τ hτ hτ3 => h2.2.1 τ hτ hτ3 (hfin τ hτ))
    · exact fun τ hτ => h2.2.2 τ hτ (hfin τ hτ)
  · refine ⟨a/6,0,0,a/6,0,0,by positivity,by linarith only [ha],le_rfl,le_rfl,
      by positivity,by linarith only [ha],le_rfl,le_rfl,?_⟩
    dsimp only
    intro Λ R d D Ω r φ _ _ _ hdev _ hNorm _ hb
    exact (hv ⟨ctxPersStep0_one_le_K hdev ha.le hb,YClass.yNorm_nonneg.trans hNorm⟩).elim

end CriticalCollapse.Pers259.Repaired
