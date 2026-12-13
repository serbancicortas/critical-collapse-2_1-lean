module

public import CriticalCollapse.Proofs.C3xCont212.HolderCompactness
public import CriticalCollapse.Proofs.C3xH3_200.Factors
public import CriticalCollapse.Proofs.Loc4Thm171.JetBounds

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Znorm186 Loc4Tame157 Loc4Thm171
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-X: the two landed ordered-jet
conventions agree after reversing the word. -/
theorem c3x_flatWord_foldr (D : Set (ℝ × ℝ)) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    flatWordDerivative D w f = w.reverse.foldr (fun b g => pd D b g) f := by
  rw [flatWord_eq_wordPartial_reverse]
  have hh : ∀ (v : List Bool) (g : ℝ × ℝ → ℝ),
      GGGou2.wordPartial D v g = v.foldr (fun b h => pd D b h) g := by
    intro v
    induction v with
    | nil => intro g; rfl
    | cons b v ih => intro g; cases b <;> simp [GGGou2.wordPartial,List.foldr_cons,ih,pd]
  exact hh _ _

/-- Graph node C3-X, Arzela-Ascoli input: uniform
classical bounds and the source top Z bound supply compactness through the
same derivative order. Lower jets use C3X-Z1; the top jets use Z3. -/
theorem c3x_fieldLimit_of_top {t₀ δ α L Z : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hL : 0 ≤ L) (hZ : 0 ≤ Z)
    {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfs : ∀ k, ContDiffOn ℝ n (fs k) (deltaJ t₀ δ))
    (hb : ∀ k i, i ≤ n → fieldOrderNorm i (deltaJ t₀ δ) (fs k) ≤ L)
    (hz : ∀ k, zTop n α (deltaJ t₀ δ) (fs k) ≤ ENNReal.ofReal Z)
    (hl : TendstoUniformlyOn fs f atTop (deltaJ t₀ δ)) :
    ContDiffOn ℝ n f (deltaJ t₀ δ) ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      UniformJetLimit n (deltaJ t₀ δ) (fun k => fs (σ k)) f := by
  let C := 4*L+Z
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLC : L ≤ C := by dsimp [C]; linarith
  apply c3x_fieldLimit (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
    (uniqueDiffOn_deltaJ t₀ hδ) (subset_closure_interior_deltaJ t₀ hδ)
    (by linarith : 0 < α-1/2) hC hfs
  · intro k
    exact (jetDist_of_orderBounds (isCompact_deltaJ t₀ δ)
      (uniqueDiffOn_deltaJ t₀ hδ) hL (hfs k) (hb k)).mono hLC
  · intro k w hw
    have hh := C3xH3_200.lower_jet_norm hδ hδ1 hα hα1 hL hZ
      (show 4*L ≤ C by dsimp [C]; linarith)
      (show L+Z ≤ C by dsimp [C]; linarith) (hfs k) (hb k) (hz k)
      w.reverse (by simpa using hw)
    rw [c3x_flatWord_foldr]
    have h1 : holderSemi (α-1/2) (deltaJ t₀ δ)
        (w.reverse.foldr (fun b g => pd (deltaJ t₀ δ) b g) (fs k)) ≤
        zSemi α (deltaJ t₀ δ) (w.reverse.foldr (fun b g => pd (deltaJ t₀ δ) b g) (fs k)) :=
      le_self_add
    have h2 : zSemi α (deltaJ t₀ δ) (w.reverse.foldr (fun b g => pd (deltaJ t₀ δ) b g) (fs k)) ≤
        zNorm α (deltaJ t₀ δ) (w.reverse.foldr (fun b g => pd (deltaJ t₀ δ) b g) (fs k)) :=
      le_add_self
    exact h1.trans (h2.trans hh)
  · exact hl

end CriticalCollapse.C3xCont212
