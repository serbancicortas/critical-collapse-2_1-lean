module

public import CriticalCollapse.Proofs.P66ExtA.Size
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P:exterior-region-epsilon-proposition#difference-bootstrap-ext
(EXTE-CLOSE §3.6): on a negative cone with |u|<=1, an eta loss implies
its printed 2 eta loss, with the same constant. -/
theorem loss_weaken {u η s : ℝ} (hu : u < 0) (hu1 : -1 ≤ u) (hη : 0 ≤ η) :
    |u| ^ (s-η) ≤ |u| ^ (s-2*η) := by
  apply Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (ne_of_lt hu))
  · rw [abs_of_neg hu]; linarith
  · linarith

/-- Graph node P:exterior-region-epsilon-proposition#difference-bootstrap-ext
(TeX L.2819–2826; EXTE-CLOSE §3.6): from the entire EXT-BOOT conclusion,
including its four pointwise controls and the two energy controls with eta
loss, obtain all four printed 2-eta bootstrap bounds. The same constant
works for the whole epsilon family; the predecessor is not instantiated.
The pairing is the same label (u,Vtilde=V) on the existing common width. -/
theorem exteriorRegionEpsilonProposition_differenceBootstrapExt_of_inputs
    {E : Set ℝ} {a W q α η B : ℝ} {b : ℝ → ℝ}
    {D_bg : Set (ℝ × ℝ)} {Dε : ℝ → Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Ωε rε φε : ℝ → ℝ × ℝ → ℝ}
    (ha : -1 ≤ a) (hb : ∀ ε ∈ E, b ε < 0)
    (hε : ∀ ε ∈ E, 0 ≤ ε) (hη : 0 ≤ η)
    (hExtBoot : ∃ C > 0, ∀ ε ∈ E, ∀ p ∈ exteriorRectangle a (b ε) W,
      let dV := fun x => partialV (Dε ε) (φε ε) x - (1-ε)*partialV D_bg φ x
      let du := fun x => partialU (Dε ε) (φε ε) x - (1-ε)*partialU D_bg φ x
      |dV p| ≤ C * ε * |p.1| ^ (q+1-η) ∧
      |du p| ≤ C * ε * |p.1| ^ (1-α-η) ∧
      |Real.log (Ωε ε p) - Real.log (Ω p)| ≤ min (C*ε*|p.1| ^ (-η)) B ∧
      |Ωε ε p - Ω p| ≤ C * ε * |p.1| ^ (q-η) ∧
      |partialV (Dε ε) (rε ε) p - partialV D_bg r p| ≤
        C * ε * |p.1| ^ (q+2-η) ∧
      ((∫ v in (0 : ℝ)..p.2, (dV (p.1,v)) ^ 2) +
        ∫ u in p.1..b ε, ∫ v in (0 : ℝ)..p.2, (1/|u|)*(dV (u,v)) ^ 2) ≤
          C * ε ^ 2 * |p.1| ^ (2*(q+1-η)) ∧
      (∫ u in p.1..b ε, |u| * (du (u,p.2)) ^ 2) ≤
        C * ε ^ 2 * |p.1| ^ (2*(2-α-η))) :
    ∃ C > 0, ∀ ε ∈ E, ∀ p ∈ exteriorRectangle a (b ε) W,
      let dV := fun x => partialV (Dε ε) (φε ε) x - (1-ε)*partialV D_bg φ x
      let du := fun x => partialU (Dε ε) (φε ε) x - (1-ε)*partialU D_bg φ x
      ((∫ v in (0 : ℝ)..p.2, (dV (p.1,v)) ^ 2) +
        ∫ u in p.1..b ε, ∫ v in (0 : ℝ)..p.2, (1/|u|)*(dV (u,v)) ^ 2) ≤
          C * ε ^ 2 * |p.1| ^ (2*(q+1-2*η)) ∧
      (∫ u in p.1..b ε, |u| * (du (u,p.2)) ^ 2) ≤
        C * ε ^ 2 * |p.1| ^ (2*(2-α-2*η)) ∧
      |Ωε ε p - Ω p| ≤ C * ε * |p.1| ^ (q-2*η) ∧
      |partialV (Dε ε) (rε ε) p - partialV D_bg r p| ≤
        C * ε * |p.1| ^ (q+2-2*η) := by
  obtain ⟨C,hC,hBoot⟩ := hExtBoot
  refine ⟨C,hC,?_⟩
  intro ε he p hp
  have he0 := hε ε he
  have hu : p.1 < 0 := hp.1.2.trans_lt (hb ε he)
  have hu1 : -1 ≤ p.1 := ha.trans hp.1.1
  obtain ⟨hφV,hφu,hω,hΩ,hrV,hA₁,hA₂⟩ := hBoot ε he p hp
  dsimp only
  have hweight₁ : |p.1| ^ (2*(q+1-η)) ≤ |p.1| ^ (2*(q+1-2*η)) := by
    apply Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (ne_of_lt hu))
    · rw [abs_of_neg hu]; linarith
    · linarith
  have hweight₂ : |p.1| ^ (2*(2-α-η)) ≤ |p.1| ^ (2*(2-α-2*η)) := by
    apply Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (ne_of_lt hu))
    · rw [abs_of_neg hu]; linarith
    · linarith
  exact ⟨hA₁.trans (mul_le_mul_of_nonneg_left hweight₁ (by positivity)),
    hA₂.trans (mul_le_mul_of_nonneg_left hweight₂ (by positivity)),
    hΩ.trans (mul_le_mul_of_nonneg_left (loss_weaken hu hu1 hη) (by positivity)),
    hrV.trans (mul_le_mul_of_nonneg_left (loss_weaken hu hu1 hη) (by positivity))⟩

end CriticalCollapse.P66ExtA
