module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

/-!
# B0-REG41, step S3 bridge: ordered coordinate words to Fréchet derivatives (all orders)

 Lean task for B0-REG41 (DEPGRAPH LEAN_NOTE): continuous extensions of all ordered
words in `partialU` / `partialV` of length `j` give a continuous extension of
`iteratedFDerivWithin ℝ j f`, the `hext` input of B0-ONESIDE (`Calc.b0Oneside_contDiffOn`).
This covers every order `j` (in particular `j = 2, 3, 4`), extending the `j = 1` case
`Chi.b0Reg41_orderOneExtension`.
-/

namespace CriticalCollapse
namespace B0

open Set

/-- Coordinate direction in the chart `(u,V)`: `true` is `∂_u` (vector `(1,0)`), `false` is
`∂_V` (vector `(0,1)`). -/
def reg41Dir (b : Bool) : ℝ × ℝ := if b then ((1 : ℝ), (0 : ℝ)) else ((0 : ℝ), (1 : ℝ))

/-- The coordinate functional dual to `reg41Dir`. -/
noncomputable def reg41Coord (b : Bool) : ℝ × ℝ →L[ℝ] ℝ :=
  if b then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The within-`D` coordinate partial `∂_u` (`b = true`) or `∂_V` (`b = false`); it is the
frozen `partialU D` / `partialV D` (`reg41Partial_true`, `reg41Partial_false`). -/
noncomputable def reg41Partial (b : Bool) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ f D p (reg41Dir b)

theorem reg41Partial_true (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    reg41Partial true D f = partialU D f := by
  funext p; simp [reg41Partial, reg41Dir, partialU]

theorem reg41Partial_false (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    reg41Partial false D f = partialV D f := by
  funext p; simp [reg41Partial, reg41Dir, partialV]

/-- The ordered coordinate word `∂_{w 0} ∂_{w 1} ⋯ ∂_{w (j-1)} f` of length `j` (outermost
derivative first), each partial taken within `D` (: the partials
`∂_u^a ∂_V^b`, in every order). -/
noncomputable def reg41Word (D : Set (ℝ × ℝ)) : (j : ℕ) → (Fin j → Bool) → (ℝ × ℝ → ℝ) →
    (ℝ × ℝ → ℝ)
  | 0, _, f => f
  | j + 1, w, f => reg41Partial (w 0) D (reg41Word D j (Fin.tail w) f)

/-- On a set with unique derivatives, the `j`-th within derivative evaluated on coordinate
directions is the corresponding ordered coordinate word. -/
theorem iteratedFDerivWithin_dir_eq_reg41Word {s : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s)
    {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f s) :
    ∀ (j : ℕ), j ≤ N → ∀ (w : Fin j → Bool), ∀ x ∈ s,
      iteratedFDerivWithin ℝ j f s x (fun i => reg41Dir (w i)) = reg41Word s j w f x := by
  intro j
  induction j with
  | zero =>
    intro _ w x _
    simp [reg41Word, iteratedFDerivWithin_zero_apply]
  | succ j ih =>
    intro hj w x hx
    have hjN : j ≤ N := by omega
    have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ j f s) s x :=
      hf.differentiableOn_iteratedFDerivWithin (m := j) (by exact_mod_cast (show j < N by omega))
        hs x hx
    rw [iteratedFDerivWithin_succ_apply_left]
    rw [← fderivWithin_continuousMultilinear_apply_const_apply (hs x hx) hdiff]
    have heq : EqOn (fun y => iteratedFDerivWithin ℝ j f s y
        (Fin.tail (fun i => reg41Dir (w i)))) (reg41Word s j (Fin.tail w) f) s := by
      intro y hy
      exact ih hjN (Fin.tail w) y hy
    rw [fderivWithin_congr heq (heq hx)]
    rfl

/-- Multilinear expansion on coordinate directions. -/
theorem reg41_multilinear_expand {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ) (m : Fin j → ℝ × ℝ) :
    M m = ∑ w : Fin j → Bool, (∏ i, reg41Coord (w i) (m i)) * M (fun i => reg41Dir (w i)) := by
  have hm : m = fun i => ∑ b : Bool, reg41Coord b (m i) • reg41Dir b := by
    funext i
    obtain ⟨x, y⟩ := m i
    simp [reg41Coord, reg41Dir]
  conv_lhs => rw [hm]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

/-- The elementary multilinear map `m ↦ ∏ i, (m i)_{w i}`. -/
noncomputable def reg41Mono {j : ℕ} (w : Fin j → Bool) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) ℝ).compContinuousLinearMap
    (fun i => reg41Coord (w i))

theorem reg41Mono_apply {j : ℕ} (w : Fin j → Bool) (m : Fin j → ℝ × ℝ) :
    reg41Mono w m = ∏ i, reg41Coord (w i) (m i) := by
  simp [reg41Mono]

/-- Graph node B0-REG41, S3 bridge (all orders; Lean task): let `s` have unique
derivatives, `f ∈ C^N(s)`, `T ⊆ s` with unique derivatives, and `j ≤ N`. If every ordered
coordinate word of length `j` (partials within `s`) has a representative continuous on `S` that
agrees with it on `T`, then `iteratedFDerivWithin ℝ j f T` has a continuous extension to `S`. -/
theorem reg41_iteratedFDerivWithin_extension {s T S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s)
    (hT : UniqueDiffOn ℝ T) (hTs : T ⊆ s) {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f s)
    {j : ℕ} (hj : j ≤ N)
    (hW : ∀ w : Fin j → Bool, ∃ G : ℝ × ℝ → ℝ, ContinuousOn G S ∧ EqOn G (reg41Word s j w f) T) :
    ∃ F : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × ℝ) ℝ,
      ContinuousOn F S ∧ EqOn F (iteratedFDerivWithin ℝ j f T) T := by
  choose G hGc hGeq using hW
  refine ⟨fun x => ∑ w : Fin j → Bool, G w x • reg41Mono w, ?_, ?_⟩
  · exact continuousOn_finsetSum _ fun w _ => (hGc w).smul continuousOn_const
  · intro x hx
    have hfj : ContDiffOn ℝ j f s := hf.of_le (by exact_mod_cast hj)
    have hsub : iteratedFDerivWithin ℝ j f T x = iteratedFDerivWithin ℝ j f s x :=
      iteratedFDerivWithin_subset hTs hT hs hfj hx
    ext m
    simp only [sum_apply, smul_apply,
      reg41Mono_apply, smul_eq_mul]
    rw [reg41_multilinear_expand (iteratedFDerivWithin ℝ j f T x) m]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hsub, iteratedFDerivWithin_dir_eq_reg41Word hs hf j hj w x (hTs hx), ← hGeq w hx,
      mul_comm]

end B0
end CriticalCollapse
