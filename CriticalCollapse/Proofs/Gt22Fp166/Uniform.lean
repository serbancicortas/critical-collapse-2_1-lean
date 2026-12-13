module

public import CriticalCollapse.Proofs.Gt22Fp166.Induction

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GtMisc GGGou2

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.722–723,
L.738–741), full constant scope: fix k, L=|Lambda|, the positive radius gap,
the two lengths, and numerical controls of the source edge norms. One
constant then bounds all scalar/lapse words through k and radius words
through k+1 for every development with those controls. The H1 base uses
the landed first-order constant; all higher steps are proved above. -/
theorem gt22_higherOrderInduction_uniform (k : ℕ) (L r₀ U V E c A : ℝ)
    (hk : 2 ≤ k) (hL : 0 < L) (hr₀ : 0 < r₀) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hE : 0 < E) (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ B > 0, ∀ (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k (-L) rIn φd D Ω r φ →
      RectanglePast D S u₁ u₂ v₁ v₂ → u₁ ≤ u₂ → v₁ ≤ v₂ →
      u₂-u₁=U → v₂-v₁=V → (∀ p ∈ S, r₀ ≤ r p) →
      EdgeControl D u₁ u₂ v₁ v₂ E c Ω r φ →
      (∀ w : List Bool, w.length ≤ k+1 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |wordPartial D w r p| ≤ A) →
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
        |wordPartial D w φ p| ≤ A ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A) →
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ B ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ B) ∧
      (∀ w : List Bool, w.length ≤ k+1 → ∀ p ∈ S, |wordPartial D w r p| ≤ B) := by
  let F := firstOrderConstant (-L) r₀ U V E c
  have hF : 0 < F := gt22_firstOrderConstant_pos hr₀ hU hV hE hc
  let C := F+|(-L)|/2*F^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFC : F ≤ C := by dsimp [C]; nlinarith [mul_nonneg (div_nonneg (abs_nonneg (-L)) (by norm_num : (0:ℝ)≤2)) (sq_nonneg F)]
  obtain ⟨C₂,hC₂,hstep⟩ := gt22_higherOrderInduction_step_uniform 1 (-L) r₀ C A U V
    le_rfl hr₀ hC hA hU hV
  obtain ⟨B,hB,hiter⟩ := gt22_higherOrderInduction_fromH2_uniform (k-2) (-L) r₀ C₂ A U V
    hr₀ hC₂.le hA hU hV
  refine ⟨B,hB,?_⟩
  intro rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv hlenU hlenV hr HE edgeR edgeP
  have hbF : FirstOrderBound D S F Ω r φ := by
    have hb := gt22_firstOrder_uniform hdev (by linarith : -L<0) H hu hv hr₀ hr hE hc HE
    simpa only [hlenU,hlenV] using hb
  have hb1 := gt22_induction_base_of_firstOrder hdev (fun _ hp => (H.subset hp).2) hF.le hbF
  have hb2 := hstep k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hk H hu hv hlenU.le hlenV.le hr
    hb1.2 (fun w hw p hp => ⟨((hb1.1 w hw p hp).1).trans hFC,((hb1.1 w hw p hp).2).trans hFC⟩)
    (fun w hw => edgeR w (by omega)) (fun w hw => edgeP w (by omega))
  have hb := hiter k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev (by omega) H hu hv hlenU.le hlenV.le hr
    hb2.2 hb2.1 (fun w hw => edgeR w (by omega)) (fun w hw => edgeP w (by omega))
  exact ⟨fun w hw => hb.1 w (by omega),fun w hw => hb.2 w (by omega)⟩

end CriticalCollapse.Gt22Fp166
