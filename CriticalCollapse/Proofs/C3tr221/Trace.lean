module

public import CriticalCollapse.Proofs.C3x213.Root
public import CriticalCollapse.Proofs.Inv.INVp

@[expose] public section
namespace CriticalCollapse.C3tr221
open Set Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Loc4Tame157 Znorm186 Abel
open Loc4Thm171 Loc4Inv163 C3xCont212
open _root_.CriticalCollapse.Inv
open _root_.CriticalCollapse.YClass
open scoped ENNReal

/-- Graph node C3-TR, core step: for a GT-CT-14 ball element `X` in the
uniqueness class `U_J` (so `X = Sigma(F)`), the scalar correction `S[N]` lies in the field class
`X^3_alpha` (finite classical `C^3` norm and finite Hölder and weighted Hölder quotients), and its
cone trace `K(F) = S[N](t₀,·)` lies in `Y^3_alpha([0,δ])` with
`‖K(F)‖_{Y^3} ≤ 2 C_SN δ^{1-β}` (`C3-INV'` applied to `S[N]`, then `C3-X(c)`). -/
theorem c3Tr_trace_of_ball {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hball : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hclass : X ∈ classUJ Λ F t₀ δ) :
    MemX3Alpha α t₀ δ (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) ∧
    MemY3 α δ (outgoingTraceData (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) t₀) ∧
    y3Norm α δ (outgoingTraceData (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) t₀) ≤
      2 * (cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
        δ^(1-(α-1/2))) := by
  obtain ⟨h3, hz, hx⟩ := C3x213.c3x_scalarCorrection hΛ hα hα1 hδ hF hFH hwidth hball hclass
  set g := sideS (SmallSet2.Unique.scalarSource t₀ δ X) with hg
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  have hzr : zTop 3 α (deltaJ t₀ δ) g ≤ ENNReal.ofReal (zTop 3 α (deltaJ t₀ δ) g).toReal := by
    rw [ENNReal.ofReal_toReal hz.ne]
  obtain ⟨hHb, hWb, -⟩ := Znorm186.fieldSemis_le_zTop hu h3 ENNReal.toReal_nonneg hzr
  have hCk : BddAbove (fieldCkSet 3 (deltaJ t₀ δ) g) :=
    bddAbove_fieldCkSet (isCompact_deltaJ t₀ δ) hu h3
  have hmem : MemX3Alpha α t₀ δ g := ⟨hα, hα1, hδ, h3, hCk, hHb, hWb⟩
  obtain ⟨hY, hn1, hn2⟩ := Inv.c3Invp_trace hmem t₀ ⟨le_rfl, by linarith⟩
  have e : t₀ + δ - t₀ = δ := by ring
  rw [e] at hY hn1
  refine ⟨hmem, hY, hn1.trans (hn2.trans ?_)⟩
  linarith

/-- Graph node C3-TR: under the C3-X hypotheses (`Λ < 0`, `α ∈ (1/2,1)`,
`β = α-1/2`, `0 < δ ≤ δ_{3X}`, `F ∈ C^{3,β}(J)`), the GT-CT-14 solution `Sigma(F)` (the fixed
point in the ball, also the unique element of `U_J`) has scalar correction `S[N]` whose cone
trace `K(F) := S[N](t₀,·)` (vertex `t₀`, represented on `[0,δ]`) lies in `Y^3_alpha` with
`‖K(F)‖_{Y^3} ≤ 2 C_SN δ^{1-β}`. -/
theorem c3Tr_coneTrace {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∃ X : Triple, X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)) ∧
      EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ) ∧
      X ∈ classUJ Λ F t₀ δ ∧
      (∀ Y ∈ classUJ Λ F t₀ δ,
        EqOn X.1 Y.1 (deltaJ t₀ δ) ∧
        EqOn X.2.1 Y.2.1 (deltaJ t₀ δ) ∧
        EqOn X.2.2 Y.2.2 (deltaJ t₀ δ)) ∧
      MemY3 α δ (outgoingTraceData (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) t₀) ∧
      y3Norm α δ (outgoingTraceData (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) t₀) ≤
        2 * (cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
          δ^(1-(α-1/2))) := by
  obtain ⟨X, hball, h1, h2, h3, hX, huniq, -⟩ :=
    C3x213.c3x_centreEstimate hΛ hα hα1 hδ hF hFH hwidth
  obtain ⟨-, hY, hn⟩ := c3Tr_trace_of_ball hΛ hα hα1 hδ hF hFH hwidth hball hX
  exact ⟨X, hball, h1, h2, h3, hX, huniq, hY, hn⟩

end CriticalCollapse.C3tr221
