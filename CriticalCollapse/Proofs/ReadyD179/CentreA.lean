module

public import CriticalCollapse.Proofs.ReadyD179.Assemble
public import CriticalCollapse.Proofs.ZClass.End
public import CriticalCollapse.Proofs.FlaCm3.Local
public import CriticalCollapse.Proofs.GtCt14.CentreA

/-!
# C3X-H2 assembly: the centre datum `A[F]`

Source: L.312-316 ("`∂²A[F]` bound `C_A η₂`") with C3X-END and LOC4-A
(`∂_ρ^a∂_t^bA[F] = T_a[F^{(a+b)}]`, FL-A word formula).
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass Abel Loc4 Loc4b Flat CriticalCollapse.GtCt14
open scoped Real

/-- C3X-H2 (C3X-END): for `F ∈ C²(J)` with `[F'']_β < ∞`, every one of the
three canonical second partials of `A[F]` (`flatA F t ρ`, i.e. `centreA F`) satisfies
`⟨∂²A[F]⟩ ≤ C_A [F'']_β`, `C_A = 20 + 9/(1-α)`. -/
theorem centreA_second_zSemi {t₀ δ α : ℝ} (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hH : holderSemi1 (α - 1/2) (Icc t₀ (t₀ + δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀ + δ))) < ⊤) :
    let Δ := sideTriangle t₀ δ
    zSemi α Δ (partialU Δ (partialU Δ (centreA F))) ≤
        ENNReal.ofReal (20 + 9 / (1 - α)) *
          holderSemi1 (α - 1/2) (Icc t₀ (t₀ + δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀ + δ))) ∧
      zSemi α Δ (partialU Δ (partialV Δ (centreA F))) ≤
        ENNReal.ofReal (20 + 9 / (1 - α)) *
          holderSemi1 (α - 1/2) (Icc t₀ (t₀ + δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀ + δ))) ∧
      zSemi α Δ (partialV Δ (partialV Δ (centreA F))) ≤
        ENNReal.ofReal (20 + 9 / (1 - α)) *
          holderSemi1 (α - 1/2) (Icc t₀ (t₀ + δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀ + δ))) := by
  intro Δ
  set J := Icc t₀ (t₀ + δ) with hJ
  set G := iteratedDerivWithin 2 F J with hG
  have hGc : ContinuousOn G J :=
    hF.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hword : ∀ w : List Bool, w.length = 2 → ∀ p ∈ Δ,
      flatWordDerivative Δ w (centreA F) p = arcsineAvg (w.count true) G p := by
    intro w hw p hp
    have h := flACm3_word_formula (m := 2) hδ hF w hw.le p hp
    rw [hw] at h
    show flatWordDerivative Δ w (fun q => flatA F q.2 q.1) p =
      (1 / π) * ∫ s in (-1 : ℝ)..1, s ^ (w.count true) * G (p.2 + p.1 * s) *
        (1 - s ^ 2) ^ (-(1 / 2 : ℝ))
    exact h
  have key : ∀ (w : List Bool) (hw : w.length = 2) (f : ℝ × ℝ → ℝ),
      EqOn f (flatWordDerivative Δ w (centreA F)) Δ →
      zSemi α Δ f ≤ ENNReal.ofReal (20 + 9 / (1 - α)) * holderSemi1 (α - 1/2) J G := by
    intro w hw f hf
    rw [C3Ab3Full.zSemi_congr (fun p hp => (hf hp).trans (hword w hw p hp))]
    have := (c3xEnd_arcsine t₀ δ α hδ hα hα1 (w.count true)
      (by have := List.count_le_length (a := true) (l := w); omega) G hGc hH).2.2.2
    rw [sidewaysTriangle_eq] at this
    exact this
  refine ⟨key [true, true] rfl _ (fun p hp => rfl), key [false, true] rfl _ (fun p hp => rfl),
    key [false, false] rfl _ (fun p hp => rfl)⟩

end CriticalCollapse.ReadyD179
