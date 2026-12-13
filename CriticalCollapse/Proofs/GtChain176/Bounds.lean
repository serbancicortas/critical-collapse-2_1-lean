module

public import CriticalCollapse.Proofs.Gt22Fp166.Uniform

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtMisc GtCore148 Gt22Fp166 GGGou2

/-- Graph node GT-22: every scalar and log
lapse derivative through k, every radius derivative through k+1, and the
lapse and its inverse are bounded on S. All derivatives are within D. -/
theorem gt22 {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    ∃ C > 0,
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ S, |wordPartial D w φ p| ≤ C) ∧
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ S,
        |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) ∧
      (∀ w : List Bool, w.length ≤ k+1 → ∀ p ∈ S, |wordPartial D w r p| ≤ C) ∧
      (∀ p ∈ S, Ω p ≤ C ∧ (Ω p)⁻¹ ≤ C) := by
  obtain ⟨B,hB,bp,br⟩ := gt22_higherOrderInduction hdev hΛ H hu hv hr₀ hr
  obtain ⟨F,hF,hfirst⟩ := gt22_firstOrderBound hdev hΛ H hu hv hr₀ hr
  refine ⟨B+F,by positivity,?_,?_,?_,?_⟩
  · intro w hw p hp
    exact (bp w hw p hp).1.trans (by linarith)
  · intro w hw p hp
    exact (bp w hw p hp).2.trans (by linarith)
  · intro w hw p hp
    exact (br w hw p hp).trans (by linarith)
  · intro p hp
    exact ⟨(hfirst.lapse p hp).trans (by linarith),
      (hfirst.inverseLapse p hp).trans (by linarith)⟩

/-- Graph node GT-22, full constant scope:
fix k, |Lambda|, radius gap, both lengths and numerical controls of the
source edge norms first. A single constant works for every development
with these controls. E and c are the landed edge controls, and A controls
all transversal-inclusive edge words at the source orders. -/
theorem gt22_uniform (k : ℕ) (L r₀ U V E c A : ℝ)
    (hk : 2 ≤ k) (hL : 0 < L) (hr₀ : 0 < r₀) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hE : 0 < E) (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k (-L) rIn φd D Ω r φ →
      RectanglePast D S u₁ u₂ v₁ v₂ → u₁ ≤ u₂ → v₁ ≤ v₂ →
      u₂-u₁=U → v₂-v₁=V → (∀ p ∈ S, r₀ ≤ r p) →
      EdgeControl D u₁ u₂ v₁ v₂ E c Ω r φ →
      (∀ w : List Bool, w.length ≤ k+1 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |wordPartial D w r p| ≤ A) →
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
        |wordPartial D w φ p| ≤ A ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A) →
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ S, |wordPartial D w φ p| ≤ C) ∧
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ S,
        |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) ∧
      (∀ w : List Bool, w.length ≤ k+1 → ∀ p ∈ S, |wordPartial D w r p| ≤ C) ∧
      (∀ p ∈ S, Ω p ≤ C ∧ (Ω p)⁻¹ ≤ C) := by
  obtain ⟨B,hB,hbound⟩ := gt22_higherOrderInduction_uniform k L r₀ U V E c A
    hk hL hr₀ hU hV hE hc hA
  let F := firstOrderConstant (-L) r₀ U V E c
  have hF : 0 < F := gt22_firstOrderConstant_pos hr₀ hU hV hE hc
  refine ⟨B+F,by positivity,?_⟩
  intro rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv hlenU hlenV hr HE edgeR edgeP
  obtain ⟨bp,br⟩ := hbound rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv
    hlenU hlenV hr HE edgeR edgeP
  have hbF : FirstOrderBound D S F Ω r φ := by
    have hb := gt22_firstOrder_uniform hdev (by linarith : -L<0) H hu hv hr₀ hr hE hc HE
    simpa only [hlenU,hlenV] using hb
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw p hp
    exact (bp w hw p hp).1.trans (by linarith)
  · intro w hw p hp
    exact (bp w hw p hp).2.trans (by linarith)
  · intro w hw p hp
    exact (br w hw p hp).trans (by linarith)
  · intro p hp
    exact ⟨(hbF.lapse p hp).trans (by linarith),(hbF.inverseLapse p hp).trans (by linarith)⟩

end CriticalCollapse.GtChain176
