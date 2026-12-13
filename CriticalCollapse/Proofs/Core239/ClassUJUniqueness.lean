module

public import CriticalCollapse.Proofs.Core239.ClassicalUniqueness
public import CriticalCollapse.Proofs.Core239.Translation
public import CriticalCollapse.Proofs.Core239.VcImage

@[expose] public section
namespace CriticalCollapse.Core239
open Set CentreExt DoubleNull GtCore148 GtMisc Loc4 GtCt14 SmallSet2.Unique

/-- Graph node CTX-VC, normalized centre lapse (608): the source solution class has lapse squared equal to one at
every centre point, including both endpoints. -/
theorem classUJ_centreLapse {Λ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F 0 δ) :
    ∀ t ∈ Icc 0 δ, Real.exp (toNullField X.2.1 (t, t)) = 1 := by
  intro t ht
  have hq : (0, t) ∈ deltaJ 0 δ :=
    ⟨le_rfl, by linarith, by linarith [ht.1], by linarith [ht.2]⟩
  have hh := (hX.2.2.2.2.2.2.2 (0, t) ⟨hq, rfl⟩).2.2.1
  change Real.exp (X.2.1 (rhoTMap (t, t))) = 1
  rw [rhoTMap_diag, hh, Real.exp_zero]

/-- Graph node CTX-VC, unrestricted uniqueness in the source class
(653): at vertex zero, arbitrary classical C²
competitors with equal area-radius cone datum agree on the entire
closed triangle. Their traces need no Holder bounds or pinning. -/
theorem ctxVc_classUJ_unique_zero {Λ δ : ℝ} {F₁ F₂ ψ : ℝ → ℝ} {X₁ X₂ : Triple}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hX₁ : X₁ ∈ classUJ Λ F₁ 0 δ) (hX₂ : X₂ ∈ classUJ Λ F₂ 0 δ)
    (hd₁ : ∀ v ∈ Icc 0 δ, X₁.2.2 (v / 2, v / 2) = ψ (centreConeRadius X₁ v))
    (hd₂ : ∀ v ∈ Icc 0 δ, X₂.2.2 (v / 2, v / 2) = ψ (centreConeRadius X₂ v)) :
    EqOn X₁.1 X₂.1 (deltaJ 0 δ) ∧ EqOn X₁.2.1 X₂.2.1 (deltaJ 0 δ) ∧
      EqOn X₁.2.2 X₂.2.2 (deltaJ 0 δ) := by
  have hsol₁ := classUJ_isDoubleNullSolution hΛ hδ hX₁
  have hsol₂ := classUJ_isDoubleNullSolution hΛ hδ hX₂
  have hc₁ := classUJ_regularCentre hΛ hδ hX₁
  have hc₂ := classUJ_regularCentre hΛ hδ hX₂
  simp only [zero_add] at hsol₁ hsol₂ hc₁ hc₂
  have hd₁' : ∀ v ∈ Icc 0 δ, toNullField X₁.2.2 (0, v) = ψ (toNullField X₁.1 (0, v)) := by
    intro v hv
    simpa only [toNullField, Function.comp_def, rhoTMap, sub_zero, add_zero, centreConeRadius] using hd₁ v hv
  have hd₂' : ∀ v ∈ Icc 0 δ, toNullField X₂.2.2 (0, v) = ψ (toNullField X₂.1 (0, v)) := by
    intro v hv
    simpa only [toNullField, Function.comp_def, rhoTMap, sub_zero, add_zero, centreConeRadius] using hd₂ v hv
  have hh := ctxVc_classicalUniqueness hΛ hδ hsol₁ hsol₂ hc₁ hc₂
    (classUJ_centreLapse hδ hX₁) (classUJ_centreLapse hδ hX₂) hd₁' hd₂'
  have hnull (p : ℝ × ℝ) (hp : p ∈ deltaJ 0 δ) :
      (p.2 - p.1, p.2 + p.1) ∈ centreTriangle 0 δ :=
    ⟨by linarith [hp.2.2.1], by linarith [hp.1], by linarith [hp.2.2.2]⟩
  have hback (p : ℝ × ℝ) : rhoTMap (p.2 - p.1, p.2 + p.1) = p := by
    ext <;> dsimp [rhoTMap] <;> ring
  refine ⟨?_, ?_, ?_⟩ <;> intro p hp
  · simpa only [toNullField, Function.comp_def, hback] using hh.1 (hnull p hp)
  · have he := hh.2.1 (hnull p hp)
    apply Real.exp_injective
    simpa only [toNullField, Function.comp_def, hback] using he
  · simpa only [toNullField, Function.comp_def, hback] using hh.2.2 (hnull p hp)

/-- Graph node CTX-VC, unrestricted uniqueness at an arbitrary vertex
(653): two source classical C² normalized solutions
with the same area-radius cone data agree, without any trace norm,
Holder, small-width, or old-triangle agreement assumption. -/
theorem ctxVc_classUJ_unique {Λ t₀ δ : ℝ} {F₁ F₂ ψ : ℝ → ℝ} {X₁ X₂ : Triple}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hX₁ : X₁ ∈ classUJ Λ F₁ t₀ δ) (hX₂ : X₂ ∈ classUJ Λ F₂ t₀ δ)
    (hd₁ : ∀ v ∈ Icc t₀ (t₀ + δ),
      X₁.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ X₁ v))
    (hd₂ : ∀ v ∈ Icc t₀ (t₀ + δ),
      X₂.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ X₂ v)) :
    EqOn X₁.1 X₂.1 (deltaJ t₀ δ) ∧ EqOn X₁.2.1 X₂.2.1 (deltaJ t₀ δ) ∧
      EqOn X₁.2.2 X₂.2.2 (deltaJ t₀ δ) := by
  let Y₁ := shiftTriple t₀ X₁
  let Y₂ := shiftTriple t₀ X₂
  have hY₁ : Y₁ ∈ classUJ Λ (fun t => F₁ (t₀ + t)) 0 δ := by
    simpa only [sub_self] using classUJ_shift (s := t₀) hδ hX₁
  have hY₂ : Y₂ ∈ classUJ Λ (fun t => F₂ (t₀ + t)) 0 δ := by
    simpa only [sub_self] using classUJ_shift (s := t₀) hδ hX₂
  have hpoint (v : ℝ) : timeShift t₀ (v / 2, v / 2) =
      ((t₀ + v - t₀) / 2, (t₀ + (t₀ + v)) / 2) := by
    ext <;> dsimp [timeShift] <;> ring
  have hdata₁ : ∀ v ∈ Icc 0 δ, Y₁.2.2 (v / 2, v / 2) = ψ (centreConeRadius Y₁ v) := by
    intro v hv
    change X₁.2.2 (timeShift t₀ (v / 2, v / 2)) = ψ (X₁.1 (timeShift t₀ (v / 2, v / 2)))
    rw [hpoint]
    exact hd₁ (t₀ + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hdata₂ : ∀ v ∈ Icc 0 δ, Y₂.2.2 (v / 2, v / 2) = ψ (centreConeRadius Y₂ v) := by
    intro v hv
    change X₂.2.2 (timeShift t₀ (v / 2, v / 2)) = ψ (X₂.1 (timeShift t₀ (v / 2, v / 2)))
    rw [hpoint]
    exact hd₂ (t₀ + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have he := ctxVc_classUJ_unique_zero hΛ hδ hY₁ hY₂ hdata₁ hdata₂
  have hm : MapsTo (timeShift (-t₀)) (deltaJ t₀ δ) (deltaJ 0 δ) := by
    simpa only [zero_sub, neg_neg] using timeShift_maps 0 (-t₀) δ
  refine ⟨?_, ?_, ?_⟩ <;> intro p hp
  · simpa [Y₁, Y₂, shiftTriple, shiftField, timeShift] using he.1 (hm hp)
  · simpa [Y₁, Y₂, shiftTriple, shiftField, timeShift] using he.2.1 (hm hp)
  · simpa [Y₁, Y₂, shiftTriple, shiftField, timeShift] using he.2.2 (hm hp)

end CriticalCollapse.Core239
