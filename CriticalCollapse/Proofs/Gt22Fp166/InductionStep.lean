module

public import CriticalCollapse.Proofs.Gt22Fp166.ScalarPast
public import CriticalCollapse.Proofs.Gt22Fp166.LapsePast
public import CriticalCollapse.Proofs.Gt22Fp166.RadiusPast

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GtMisc GGGou2

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.738–741):
H_n implies H_(n+1) for every n>=1 below k. The constant is chosen before
all developments from n, Lambda, the radius gap, side-length bounds and
lower/edge norms only. No next interior jet or forcing bound is assumed;
the lapse bound exp(C) is derived from H_n itself. -/
theorem gt22_higherOrderInduction_step_uniform (n : ℕ) (Λ r₀ C A U V : ℝ)
    (hn : 1 ≤ n) (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ B > 0, ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ → n+1 ≤ k →
      RectanglePast D S u₁ u₂ v₁ v₂ → u₁ ≤ u₂ → v₁ ≤ v₂ →
      u₂-u₁ ≤ U → v₂-v₁ ≤ V → (∀ p ∈ S, r₀ ≤ r p) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S, |wordPartial D w r p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ C ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n+2 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |wordPartial D w r p| ≤ A) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
        |wordPartial D w φ p| ≤ A ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ B ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ B) ∧
      (∀ w : List Bool, w.length ≤ n+2 → ∀ p ∈ S, |wordPartial D w r p| ≤ B) := by
  let C₀ := C+Real.exp C
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hCC₀ : C ≤ C₀ := by dsimp [C₀]; linarith [Real.exp_pos C]
  obtain ⟨Bp,hBp,sp⟩ := gt22_scalarStep_uniform n Λ r₀ C₀ A U V hn hr₀ hC₀ hA hU hV
  let C₁ := C₀+Bp
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have h01 : C₀ ≤ C₁ := by dsimp [C₁]; linarith
  have hp1 : Bp ≤ C₁ := by dsimp [C₁]; linarith
  obtain ⟨Bw,hBw,sw⟩ := gt22_lapseStep_uniform n Λ r₀ C₁ A U V hn hr₀ hC₁ hA hU hV
  let C₂ := C₁+Bw
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have h12 : C₁ ≤ C₂ := by dsimp [C₂]; linarith
  have hw2 : Bw ≤ C₂ := by dsimp [C₂]; linarith
  obtain ⟨Br,hBr,sr⟩ := gt22_radiusStep_uniform n Λ r₀ C₂ A hr₀ hC₂ hA
  let B := C₂+Br+1
  have h2B : C₂ ≤ B := by dsimp [B]; linarith
  have hrB : Br ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hnk H hu hv hlenU hlenV hr br bp edgeR edgeP
  have hs := hdev.2.2.2.2.2.1
  have hΩ : ∀ p ∈ S, Ω p ≤ C₀ := by
    intro p hp
    have hpos := hs.2.2.2.2.2.1 p (H.subset hp).2
    have hw : Real.log (Ω p) ≤ C :=
      (le_abs_self _).trans ((bp [] (by simp) p hp).2)
    calc Ω p = Real.exp (Real.log (Ω p)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp C := Real.exp_le_exp.mpr hw
      _ ≤ C₀ := by dsimp [C₀]; linarith
  have bR₀ : ∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S, |wordPartial D w r p| ≤ C₀ :=
    fun w hw p hp => (br w hw p hp).trans hCC₀
  have bP₀ : ∀ w : List Bool, w.length ≤ n → ∀ p ∈ S,
      |wordPartial D w φ p| ≤ C₀ ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C₀ :=
    fun w hw p hp => ⟨((bp w hw p hp).1).trans hCC₀,((bp w hw p hp).2).trans hCC₀⟩
  have bφ := sp k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hnk H hu hv hlenU hlenV hr hΩ bR₀ bP₀ edgeP
  have bω := sw k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hnk H hu hv hlenU hlenV hr
    (fun p hp => (hΩ p hp).trans h01)
    (fun w hw p hp => ⟨(bR₀ w hw p hp).trans h01,(bφ w hw p hp).trans hp1⟩)
    (fun w hw p hp => ((bP₀ w hw p hp).2).trans h01) edgeP
  have br' := sr k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hnk H hr
    (fun p hp => (hΩ p hp).trans (h01.trans h12))
    (fun w hw p hp => ⟨(bR₀ w hw p hp).trans (h01.trans h12),
      (bφ w hw p hp).trans (hp1.trans h12),(bω w hw p hp).trans hw2⟩) edgeR
  exact ⟨fun w hw p hp => ⟨(bφ w hw p hp).trans (hp1.trans (h12.trans h2B)),
    (bω w hw p hp).trans (hw2.trans h2B)⟩,
    fun w hw p hp => (br' w hw p hp).trans hrB⟩

end CriticalCollapse.Gt22Fp166
