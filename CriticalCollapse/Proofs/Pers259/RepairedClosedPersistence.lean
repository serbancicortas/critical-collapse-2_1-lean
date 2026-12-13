module

public import CriticalCollapse.Proofs.Pers259.RepairedPersistence
public import CriticalCollapse.Proofs.Pers259.ClosedEndpoint

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CentreExt CextO CextO2 BdBondi
open Pers259
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-closed / #J-argument:
the source fixed-restart constant can be chosen to control every open truncation and any
closed endpoint triangle contained in D, including a. Only the source near constant is
increased; widths and constants remain fixed before all fields. -/
theorem gtCtPersL_endpoint_uniform (K M a L α : ℝ) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ ε S T : ℝ, 0 < ε ∧ 3*ε ≤ a ∧ 0 ≤ S ∧ 0 ≤ T ∧
      let A₁ := 6*(S+T*(1+S))
      let A₂ := 6*(1+S+T*(1+S))
      let C := A₂^(Nat.ceil (a/ε))*(T*(1+M))+
        (A₁*(1+M))*∑ j ∈ Finset.range (Nat.ceil (a/ε)), A₂^j
      0 ≤ C ∧
      ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
        YClass.MemY α R d → YClass.yNorm α R d ≤ M →
        centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
        (∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) ∧
        (∀ b ∈ Ioc 0 a, centreTriangle 0 b ⊆ D →
          truncatedTopTwo α b Ω r φ ≤ ENNReal.ofReal C) := by
  by_cases hv : 1 ≤ K ∧ 0 ≤ M
  · have hM : 0 ≤ M := hv.2
    obtain ⟨ε,S,T₀,hε,hεa,hS,hT₀,hA₀,hinputs⟩ := gtCtPersL_levelTwo_on_J K M a L α hv.1 hv.2 ha hα
    let A₁₀ := 6*(S+T₀*(1+S))
    let A₂₀ := 6*(1+S+T₀*(1+S))
    let P₀ := restartBound A₂₀ (A₁₀*(1+M)) (T₀*(1+M)) (Nat.ceil (a/ε))
    have hP₀ : 0 ≤ P₀ := restartBound_nonneg (zero_le_one.trans hA₀)
      (by dsimp [A₁₀]; positivity) (by positivity) _
    let T := max T₀ (7*P₀+1)
    have hT : 0 ≤ T := hT₀.trans (le_max_left _ _)
    let A₁ := 6*(S+T*(1+S))
    let A₂ := 6*(1+S+T*(1+S))
    let P := restartBound A₂ (A₁*(1+M)) (T*(1+M)) (Nat.ceil (a/ε))
    have hA : 1 ≤ A₂ := by dsimp [A₂]; nlinarith [mul_nonneg hT (by linarith : 0 ≤ 1+S)]
    have hB : 0 ≤ A₁*(1+M) := by dsimp [A₁]; positivity
    have hb : 0 ≤ T*(1+M) := by positivity
    have hP : 0 ≤ P := restartBound_nonneg (zero_le_one.trans hA) hB hb _
    have h7P : 7*P₀ ≤ P := by
      have h7T : 7*P₀ ≤ T := by have hh := le_max_right T₀ (7*P₀+1); dsimp [T]; linarith only [hh]
      have hTb : T ≤ T*(1+M) := by nlinarith only [mul_nonneg hT hv.2]
      exact (h7T.trans hTb).trans (restartBound_mono hA hB hb (Nat.zero_le _))
    refine ⟨ε,S,T,hε,hεa,hS,hT,?_,?_⟩
    · simpa only [P,restartBound_eq] using hP
    intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hbnd
    have hfin := gtCtPersL_topTwo_finite hΛ ha hdev hfill hbnd hd hNorm hα haR
    have hi := hinputs Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hbnd
    have hpre : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal P₀ := by
      intro τ hτ
      simpa only [P₀,restartBound_eq] using hi.2.2 τ hτ (hfin τ hτ)
    have h0P : P₀ ≤ P := (by nlinarith only [hP₀] : P₀ ≤ 7*P₀).trans h7P
    have hall : ∀ b ∈ Ioc 0 a, centreTriangle 0 b ⊆ D →
        truncatedTopTwo α b Ω r φ ≤ ENNReal.ofReal P := by
      intro b hb hD
      rcases hb.2.lt_or_eq with hlt | heq
      · exact (hpre b ⟨hb.1,hlt⟩).trans (ENNReal.ofReal_le_ofReal h0P)
      · subst b
        exact (gtCtPersL_closedEndpoint_bound hdev hD ha hα.1 hP₀ hpre).trans
          (ENNReal.ofReal_le_ofReal h7P)
    constructor
    · intro τ hτ
      have hh := (hpre τ hτ).trans (ENNReal.ofReal_le_ofReal h0P)
      simpa only [P,restartBound_eq] using hh
    · intro b hb hD
      simpa only [P,restartBound_eq] using hall b hb hD
  · refine ⟨a/6,0,0,by positivity,by linarith only [ha],le_rfl,le_rfl,by simp,?_⟩
    intro Λ R d D Ω r φ _ _ _ hdev _ hNorm _ hb
    exact (hv ⟨ctxPersStep0_one_le_K hdev ha.le hb,YClass.yNorm_nonneg.trans hNorm⟩).elim

/-- Graph node GT-CT-PERS-L#J-argument, closed setting: on a closed triangle in D, J=(0,a] and the same source-scoped persistence
constant controls every truncation, including the top vertex. -/
theorem gtCtPersL_jArgument_closed (K M a L α : ℝ) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      {τ | τ ∈ Ioc 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} = Ioc 0 a ∧
      ∀ τ ∈ Ioc 0 a, truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C := by
  obtain ⟨ε,S,T,_,_,_,_,hC,hall⟩ := gtCtPersL_endpoint_uniform K M a L α ha hα
  refine ⟨_,hC,?_⟩
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hD hb
  have hh := (hall Λ R d D Ω r φ hΛ hL haR hdev hd hNorm
    (fun p hp => hD hp.1) hb).2
  have hbound := fun τ hτ => hh τ hτ
    (fun p hp => hD ⟨hp.1,hp.2.1,hp.2.2.trans hτ.2⟩)
  refine ⟨Set.ext (fun τ => ⟨fun h => h.1,fun h => ⟨h,(hbound τ h).trans_lt ENNReal.ofReal_lt_top⟩⟩),hbound⟩

end CriticalCollapse.Pers259.Repaired
