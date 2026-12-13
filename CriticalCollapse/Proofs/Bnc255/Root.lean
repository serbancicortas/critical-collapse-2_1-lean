module

public import CriticalCollapse.Proofs.Bnc255.Bound
public import CriticalCollapse.Proofs.Bnc255.Regularity

/-! # BNC09-00: the C³ clause of GT-14′

Statement and assembly: L.91–136;
node contract, BNC09-00. The landed corrector
is consumed with the shape fixed by. Constants are selected as
functions of `M` alone, and all regularity is within the closed triangle.
-/

@[expose] public section

namespace CriticalCollapse.Bnc255

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique Bnc238

/-- Graph node BNC09-00: the
threshold and derivative-bound constant are positive and depend only on `M`. -/
theorem bnc0900_constants {M : ℝ} (hM : 4 ≤ M) :
    0 < delta14' M ∧ 0 < bnc0900DerivativeConstant M := by
  have hm : 0 ≤ M := by linarith
  have hC := linOpConstant_pos M hm
  have hS : 0 < sumOpConstant M := by unfold sumOpConstant; positivity
  have hd := (delta14_properties hM (le_refl (delta14 M))).1
  exact ⟨lt_min hd (by positivity), by unfold bnc0900DerivativeConstant; positivity⟩

/-- Graph node BNC09-00: the fixed
point of `Ψ` in `𝔅′` is unique on the closed triangle. -/
theorem bnc0900_fixedPoint_unique {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X Y Z : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : Y ∈ bnc0900BPrime t₀ δ F) (hZ : Z ∈ bnc0900BPrime t₀ δ F)
    (hy : EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ))
    (hz : EqOn Z.1 (bnc0900Psi Λ t₀ δ F X Z).1 (deltaJ t₀ δ) ∧
      EqOn Z.2.1 (bnc0900Psi Λ t₀ δ F X Z).2.1 (deltaJ t₀ δ) ∧
      EqOn Z.2.2 (bnc0900Psi Λ t₀ δ F X Z).2.2 (deltaJ t₀ δ)) :
    EqOn Y.1 Z.1 (deltaJ t₀ δ) ∧ EqOn Y.2.1 Z.2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 Z.2.2 (deltaJ t₀ δ) := by
  have dy := (bnc0900Corrector hΛ hδ hδ14 hF hMF hX hY hy).2.2.2
  have dz := (bnc0900Corrector hΛ hδ hδ14 hF hMF hX hZ hz).2.2.2
  exact ⟨dy.1.symm.trans dz.1, dy.2.1.symm.trans dz.2.1, dy.2.2.symm.trans dz.2.2⟩

/-- Graph node BNC09-00: for every admissible free
radius `M`, C³ centre data yield `φ,ω ∈ C³` and `r ∈ C⁴`, including the
centre and the edges. The time derivative is the fixed point in `𝔅′` and
obeys the source sum of exact top-order seminorms. No proof step is a premise. -/
theorem bnc0900_freeRadius {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
    ∃ Y ∈ bnc0900BPrime t₀ δ F,
      (EqOn (partialV (deltaJ t₀ δ) X.1) Y.1 (deltaJ t₀ δ) ∧
        EqOn (partialV (deltaJ t₀ δ) X.2.1) Y.2.1 (deltaJ t₀ δ) ∧
        EqOn (partialV (deltaJ t₀ δ) X.2.2) Y.2.2 (deltaJ t₀ δ)) ∧
      (EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
        EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
        EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ)) ∧
      Inv.fieldOrderNorm 3 (deltaJ t₀ δ) Y.1 +
        Inv.fieldOrderNorm 2 (deltaJ t₀ δ) Y.2.1 +
        Inv.fieldOrderNorm 2 (deltaJ t₀ δ) Y.2.2 ≤
          bnc0900DerivativeConstant M * fC3Norm t₀ δ F := by
  obtain ⟨Y, hY, hfix⟩ := bnc0900_fixedPoint_exists hΛ hδ hδ14 hF hMF hX
  have dt := (bnc0900Corrector hΛ hδ hδ14 hF hMF hX hY hfix).2.2.2
  have cy := bPrime_regular hδ hF hY
  obtain ⟨cf, cw, cr⟩ := bnc0900_transversal hΛ hδ hδ14 hF hMF hX
    (cy.1.congr dt.1) (cy.2.1.congr dt.2.1) (cy.2.2.congr dt.2.2)
  refine ⟨cf, cw, cr, Y, hY, dt, hfix, ?_⟩
  simpa only [topTripleDistance_zero] using
    bnc0900_fixedPoint_bound hΛ hδ hδ14 hF hMF hX hY hfix

/-- Graph node BNC09-00 (statement; proof L.102–136):
the C³ clause of GT-14′ at the exact source radius
`M = 4(1+|Λ|+‖F‖C²²)`, with the full conclusion stated directly. -/
theorem bnc0900 {Λ t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hδ14 : δ ≤ delta14' (4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2)))
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
    ∃ Y ∈ bnc0900BPrime t₀ δ F,
      (EqOn (partialV (deltaJ t₀ δ) X.1) Y.1 (deltaJ t₀ δ) ∧
        EqOn (partialV (deltaJ t₀ δ) X.2.1) Y.2.1 (deltaJ t₀ δ) ∧
        EqOn (partialV (deltaJ t₀ δ) X.2.2) Y.2.2 (deltaJ t₀ δ)) ∧
      (EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
        EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
        EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ)) ∧
      Inv.fieldOrderNorm 3 (deltaJ t₀ δ) Y.1 +
        Inv.fieldOrderNorm 2 (deltaJ t₀ δ) Y.2.1 +
        Inv.fieldOrderNorm 2 (deltaJ t₀ δ) Y.2.2 ≤
          bnc0900DerivativeConstant (4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2)) * fC3Norm t₀ δ F :=
  bnc0900_freeRadius hΛ hδ hδ14 hF le_rfl hX

end CriticalCollapse.Bnc255
