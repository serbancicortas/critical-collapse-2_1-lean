module

public import CriticalCollapse.Proofs.Gt22Fp166.InductionStep
public import CriticalCollapse.Proofs.Gt22Fp166.EdgeWords

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GtMisc GGGou2

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.738–741):
finite induction above H2, with the coefficient fixed before every
solution from the initial H2 bound, edge norm, radius gap and side lengths.
The conclusion consists directly of the scalar/lapse and radius clauses. -/
theorem gt22_higherOrderInduction_fromH2_uniform (m : ℕ) (Λ r₀ C A U V : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hA : 0 ≤ A) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ B > 0, ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ → m+2 ≤ k →
      RectanglePast D S u₁ u₂ v₁ v₂ → u₁ ≤ u₂ → v₁ ≤ v₂ →
      u₂-u₁ ≤ U → v₂-v₁ ≤ V → (∀ p ∈ S, r₀ ≤ r p) →
      (∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ S, |wordPartial D w r p| ≤ C) →
      (∀ w : List Bool, w.length ≤ 2 → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ C ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) →
      (∀ w : List Bool, w.length ≤ m+3 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |wordPartial D w r p| ≤ A) →
      (∀ w : List Bool, w.length ≤ m+2 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
        |wordPartial D w φ p| ≤ A ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A) →
      (∀ w : List Bool, w.length ≤ m+2 → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ B ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ B) ∧
      (∀ w : List Bool, w.length ≤ m+3 → ∀ p ∈ S, |wordPartial D w r p| ≤ B) := by
  induction m with
  | zero =>
    refine ⟨C+1,by positivity,?_⟩
    intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hmk H hu hv hlenU hlenV hr br bp edgeR edgeP
    exact ⟨fun w hw p hp => ⟨((bp w hw p hp).1).trans (by linarith),
      ((bp w hw p hp).2).trans (by linarith)⟩,
      fun w hw p hp => (br w hw p hp).trans (by linarith)⟩
  | succ m ih =>
    obtain ⟨C',hC',hprev⟩ := ih
    obtain ⟨B,hB,hstep⟩ := gt22_higherOrderInduction_step_uniform (m+2) Λ r₀ C' A U V
      (by omega) hr₀ hC'.le hA hU hV
    refine ⟨B,hB,?_⟩
    intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hmk H hu hv hlenU hlenV hr br bp edgeR edgeP
    have hb := hprev k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev (by omega) H hu hv hlenU hlenV hr br bp
      (fun w hw => edgeR w (by omega)) (fun w hw => edgeP w (by omega))
    have he := hstep k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev (by omega) H hu hv hlenU hlenV hr
      (fun w hw => hb.2 w (by omega)) hb.1
      (fun w hw => edgeR w (by omega)) (fun w hw => edgeP w (by omega))
    exact ⟨fun w hw => he.1 w (by omega),fun w hw => he.2 w (by omega)⟩

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.738–741):
the full finite induction in the actual node setting. 's proved H2
is the base, compact edges supply only the source transversal-inclusive
norms, and the uniform finite induction gives all orders through k
(radius through k+1). No hypothesis beyond the node setting is added. -/
theorem gt22_higherOrderInduction {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    ∃ B > 0,
      (∀ w : List Bool, w.length ≤ k → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ B ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ B) ∧
      (∀ w : List Bool, w.length ≤ k+1 → ∀ p ∈ S, |wordPartial D w r p| ≤ B) := by
  obtain ⟨C,hC,bp,br⟩ := gt22_induction_one hdev hΛ H hu hv hr₀ hr
  have hs := hdev.2.2.2.2.2.1
  have hk := hs.1
  have cw : ContDiffOn ℝ k (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  obtain ⟨Ar,hAr,er⟩ := gt22_edgeWords_bound H hs.2.1 (k+1) hs.2.2.2.1
  obtain ⟨Ap,hAp,ep⟩ := gt22_edgeWords_bound H hs.2.1 k hs.2.2.2.2.1
  obtain ⟨Aw,hAw,ew⟩ := gt22_edgeWords_bound H hs.2.1 k cw
  let A := Ar+Ap+Aw
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨B,hB,hi⟩ := gt22_higherOrderInduction_fromH2_uniform (k-2) Λ r₀ C A (u₂-u₁) (v₂-v₁)
    hr₀ hC.le hA (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have hb := hi k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev (by omega) H hu hv le_rfl le_rfl hr br bp
    (fun w hw p hp => (er w (by omega) p hp).trans (by dsimp [A]; linarith))
    (fun w hw p hp => ⟨(ep w (by omega) p hp).trans (by dsimp [A]; linarith),
      (ew w (by omega) p hp).trans (by dsimp [A]; linarith)⟩)
  refine ⟨B,hB,?_,?_⟩
  · intro w hw
    exact hb.1 w (by omega)
  · intro w hw
    exact hb.2 w (by omega)

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.738–741):
the source's next-order conclusion for every 0<=j<k, including j=0.
The proved full induction is stronger than the H_j premise and yields the
same source-scoped bound without requiring that premise separately. -/
theorem gt22_higherOrderInduction_atOrder {k j : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) (hj : j < k) :
    ∃ B > 0,
      (∀ w : List Bool, w.length ≤ j+1 → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ B ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ B) ∧
      (∀ w : List Bool, w.length ≤ j+2 → ∀ p ∈ S, |wordPartial D w r p| ≤ B) := by
  obtain ⟨B,hB,bp,br⟩ := gt22_higherOrderInduction hdev hΛ H hu hv hr₀ hr
  exact ⟨B,hB,fun w hw => bp w (by omega),fun w hw => br w (by omega)⟩

end CriticalCollapse.Gt22Fp166
