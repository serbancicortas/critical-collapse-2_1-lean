module

public import CriticalCollapse.Proofs.Pers259.RepairedClosedPersistence
public import CriticalCollapse.Proofs.C3xK.CompactBounds
public import CriticalCollapse.Proofs.Pers259.LevelOne

@[expose] public section
namespace CriticalCollapse.Pers270
open Set CentreExt CextO CextO2 BdBondi Pers259
open scoped ENNReal

/-- Graph node CTX-PERS, clause (i): both tracked
levels have one bound chosen before the development and all its fields. -/
theorem ctxPers_top_uniform (K M a L α : ℝ) (ha : 0 < a)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      ∀ τ ∈ Ioo 0 a,
        truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal C ∧
        truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C := by
  by_cases hv : 1 ≤ K ∧ 0 ≤ M
  · have hM : 0 ≤ M := hv.2
    obtain ⟨ε,S,T,_,_,hS,hT,hA,hall⟩ := gtCtPersL_levelOne K M a L α hv.1 hv.2 ha hα
    let A₁ := 6*(S+T*(1+S))
    let A₂ := 6*(1+S+T*(1+S))
    let P := restartBound A₂ (A₁*(1+M)) (T*(1+M)) (Nat.ceil (a/ε))
    have hP : 0 ≤ P := restartBound_nonneg (zero_le_one.trans hA)
      (by dsimp [A₁]; positivity) (by positivity) _
    obtain ⟨Q,hQ,htwo⟩ := Repaired.gtCtPersL_jArgument K M a L α ha hα
    refine ⟨max P Q,le_trans hP (le_max_left _ _),?_⟩
    intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb τ hτ
    have hone := (hall Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb).2.2 τ hτ
    have hone' : truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal P := by
      simpa only [P,restartBound_eq] using hone
    exact ⟨hone'.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
      ((htwo Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb).2 τ hτ).trans
        (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩
  · refine ⟨0,le_rfl,?_⟩
    intro Λ R d D Ω r φ _ _ _ hdev _ hNorm _ hb
    exact (hv ⟨ctxPersStep0_one_le_K hdev ha.le hb,YClass.yNorm_nonneg.trans hNorm⟩).elim

/-- Graph node CTX-PERS-CT, compactness input (809): the full source (K) bounds on the lower-region carrier follow from
compactness, the development and positive outgoing radius derivative. -/
theorem ctxPersCt_lowerBounds {Λ R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ K : ℝ, 1 ≤ K ∧ LowerBounds K (lowerRegion a D) D Ω r φ := by
  obtain ⟨K,hK,h⟩ := C3xK.c3xK_compactBounds hdev hΛ hD hv
  refine ⟨K,hK,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro p hp
  · exact (h p ⟨hp.1,hp.2.1,hp.2.2.1⟩).1
  · exact (h p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.1.1
  · exact (h p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.1.2
  · exact (h p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.1.1
  · exact (h p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.1.2
  · exact (h p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.2.1
  · exact (h p ⟨hp.1,hp.2.1,hp.2.2.1⟩).2.2.2.2

/-- Graph node CTX-PERS-CT, clause (i), level two:
the uniform level-two bound includes the closed endpoint, without assuming
any top-order Holder finiteness there. -/
theorem ctxPersCt_topTwo_uniform (K M a L α : ℝ) (ha : 0 < a)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      ∀ τ ∈ Ioc 0 a, truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,h⟩ := Repaired.gtCtPersL_jArgument_closed K M a L α ha hα
  exact ⟨C,hC,fun Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hD hb =>
    (h Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hD hb).2⟩

end CriticalCollapse.Pers270
