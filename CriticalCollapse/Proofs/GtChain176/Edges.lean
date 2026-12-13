module

public import CriticalCollapse.Proofs.GtChain176.JetTools
public import CriticalCollapse.Proofs.CtxHol2.EdgeHolder

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GGGou2 CtxHol Loc4b ZClass
open scoped ENNReal

/--: the sum of the two tangential top-order edge
Hölder seminorms of a field on a characteristic rectangle, with actual
within-edge derivatives. This is the source edge norm, not a result predicate. -/
noncomputable def edgeHolder (n : ℕ) (α u₀ u₁ v₀ v₁ : ℝ)
    (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin n (fun u => f (u,v₀)) (Icc u₀ u₁)) +
  holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin n (fun v => f (u₀,v)) (Icc v₀ v₁))

/-- Graph node C3-HOL: tangential within-edge
Hölder control gives the identical bounds for pure null jets on the data edges. -/
theorem c3Hol_edge_pairs {u₀ u₁ v₀ v₁ α E : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ n f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hE : 0 ≤ E) (he : edgeHolder n α u₀ u₁ v₀ v₁ f ≤ ENNReal.ofReal E) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |((pd Q true)^[n] f) (u,v₀)-((pd Q true)^[n] f) (u',v₀)| ≤ E*|u-u'|^α) ∧
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |((pd Q false)^[n] f) (u₀,v)-((pd Q false)^[n] f) (u₀,v')| ≤ E*|v-v'|^α) := by
  have hU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin n (fun u => f (u,v₀)) (Icc u₀ u₁)) ≤ ENNReal.ofReal E :=
    (le_add_of_nonneg_right (zero_le)).trans he
  have hV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin n (fun v => f (u₀,v)) (Icc v₀ v₁)) ≤ ENNReal.ofReal E :=
    (le_add_of_nonneg_left (zero_le)).trans he
  have hh := ctxHol_edge_holder_pairs hu hv n cf ENNReal.ofReal_ne_top hU hV
  simpa only [pd,ite_true,Bool.false_eq_true,ite_false,ENNReal.toReal_ofReal hE] using hh

/-- Graph node C3-HOL: lowering a tangential Hölder
exponent on a bounded edge costs only its length enlarged to one. -/
theorem c3Hol_edge_lower {a b ell E α γ : ℝ} {f : ℝ → ℝ}
    (hell : 1 ≤ ell) (hlen : b-a ≤ ell) (hE : 0 ≤ E) (hγ0 : 0 ≤ γ)
    (hγα : γ ≤ α) (hα1 : α ≤ 1)
    (he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ E*|x-y|^α) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ (ell*E)*|x-y|^γ := by
  intro x hx y hy
  have hd : |x-y| ≤ ell := abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  have hh := Long.ctxHol_rpow_lower (abs_nonneg _) hell hd hγ0 hγα hα1
  calc _ ≤ E*|x-y|^α := he x hx y hy
       _ ≤ E*(ell*|x-y|^γ) := mul_le_mul_of_nonneg_left hh hE
       _ = _ := by ring

/-- Graph node C3-HOL: all classical jets on a compact
rectangle have finite sup norms. The bound is derived, not an added hypothesis. -/
theorem c3Hol_compact_jet_bound {Q : Set (ℝ × ℝ)} (hcomp : IsCompact Q)
    (hQ : UniqueDiffOn ℝ Q) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (cf : ContDiffOn ℝ n f Q) :
    ∃ B ≥ 0, JetDist n Q f (fun _ => 0) B := by
  induction n generalizing f with
  | zero =>
    obtain ⟨A,hA⟩ := hcomp.exists_bound_of_continuousOn cf.continuousOn
    refine ⟨max 0 A,le_max_left _ _,?_⟩
    intro p hp
    simpa only [sub_zero,Real.norm_eq_abs] using (hA p hp).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨A,hA⟩ := hcomp.exists_bound_of_continuousOn cf.continuousOn
    obtain ⟨U,hU,bU⟩ := ih (pd_contDiffOn hQ cf true)
    obtain ⟨V,hV,bV⟩ := ih (pd_contDiffOn hQ cf false)
    let B := max 0 A+U+V
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨B,hB,?_⟩
    rw [jetDist_zero_succ]
    refine ⟨?_,bU.mono (by dsimp [B]; linarith [le_max_left (0:ℝ) A]),bV.mono (by dsimp [B]; linarith [le_max_left (0:ℝ) A])⟩
    intro p hp
    have hb := hA p hp
    change ‖f p‖ ≤ A at hb
    simpa only [Real.norm_eq_abs] using hb.trans (show A ≤ B by dsimp [B]; linarith [le_max_right (0:ℝ) A])

end CriticalCollapse.GtChain176
