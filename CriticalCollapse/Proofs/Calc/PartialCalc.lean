module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

/-!
# Calculus of the frozen within-set partial derivatives on `ℝ × ℝ`

Helper lemmas for the frozen carriers `partialU` / `partialV` (`fderivWithin` applied to `(1,0)`
and `(0,1)`): congruence, `C^k` bookkeeping, the symmetry of mixed partials on sets with
unique derivatives, and intervals with nonempty interior.
-/

namespace CriticalCollapse.Calc

open Set Filter Topology

/-- A continuous linear map `ℝ × ℝ → ℝ` is determined by its values at `(1,0)` and `(0,1)`. -/
theorem clm_prod_ext {L M : ℝ × ℝ →L[ℝ] ℝ} (h1 : L (1, 0) = M (1, 0))
    (h2 : L (0, 1) = M (0, 1)) : L = M := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨x, y⟩ := v
  have hv : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

/-- Decomposition of a continuous linear map `ℝ × ℝ → ℝ` along the two coordinates. -/
theorem clm_prod_decomp (L : ℝ × ℝ →L[ℝ] ℝ) :
    L = L (1, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + L (0, 1) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  clm_prod_ext (by simp) (by simp)

/-- A nontrivial interval of `ℝ` has nonempty interior. -/
theorem interior_nonempty_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    (hInt : I.Nontrivial) : (interior I).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hInt
  rcases lt_or_gt_of_ne hxy with h | h
  · exact (nonempty_Ioo.2 h).mono (isOpen_Ioo.subset_interior_iff.2
      fun z hz => hI.out hx hy ⟨hz.1.le, hz.2.le⟩)
  · exact (nonempty_Ioo.2 h).mono (isOpen_Ioo.subset_interior_iff.2
      fun z hz => hI.out hy hx ⟨hz.1.le, hz.2.le⟩)

/-- A nontrivial interval of `ℝ` has unique derivatives. -/
theorem uniqueDiffOn_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial) :
    UniqueDiffOn ℝ I :=
  uniqueDiffOn_convex hI.convex (interior_nonempty_of_ordConnected hI hInt)

/-- `partialU s` only depends on the values of `f` on `s`. -/
theorem partialU_congr {s : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g s) {x : ℝ × ℝ}
    (hx : x ∈ s) : partialU s f x = partialU s g x := by
  unfold partialU
  rw [fderivWithin_congr h (h hx)]

/-- `partialV s` only depends on the values of `f` on `s`. -/
theorem partialV_congr {s : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g s) {x : ℝ × ℝ}
    (hx : x ∈ s) : partialV s f x = partialV s g x := by
  unfold partialV
  rw [fderivWithin_congr h (h hx)]

/-- Iterated `partialV s` only depends on the values of `f` on `s`. -/
theorem iterate_partialV_congr {s : Set (ℝ × ℝ)} (j : ℕ) :
    ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g s → EqOn ((partialV s)^[j] f) ((partialV s)^[j] g) s := by
  induction j with
  | zero => intro f g h; simpa using h
  | succ j ih =>
    intro f g h x hx
    simp only [Function.iterate_succ_apply]
    exact ih (fun y hy => partialV_congr h hy) hx

/-- `fderivWithin` on `s` is `partialU • fst + partialV • snd`. -/
theorem fderivWithin_eq_partials (s : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fderivWithin ℝ f s x = partialU s f x • ContinuousLinearMap.fst ℝ ℝ ℝ +
      partialV s f x • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  clm_prod_decomp _

/-- `f ∈ C^{n+1}(s)` gives `∂_u f ∈ C^n(s)` (within-set partial). -/
theorem contDiffOn_partialU {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {n : ℕ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f s) : ContDiffOn ℝ n (partialU s f) s := by
  have h := hf.fderivWithin hs (m := n) (by push_cast; exact le_rfl)
  exact h.clm_apply contDiffOn_const

/-- `f ∈ C^{n+1}(s)` gives `∂_V f ∈ C^n(s)` (within-set partial). -/
theorem contDiffOn_partialV {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {n : ℕ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f s) : ContDiffOn ℝ n (partialV s f) s := by
  have h := hf.fderivWithin hs (m := n) (by push_cast; exact le_rfl)
  exact h.clm_apply contDiffOn_const

/-- `f ∈ C^{n+j}(s)` gives `∂_V^j f ∈ C^n(s)` (within-set partials). -/
theorem contDiffOn_iterate_partialV {s : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s) (j : ℕ) :
    ∀ (n : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + j : ℕ) f s →
      ContDiffOn ℝ n ((partialV s)^[j] f) s := by
  induction j with
  | zero => intro n f hf; simpa using hf
  | succ j ih =>
    intro n f hf
    rw [Function.iterate_succ_apply]
    exact ih n (contDiffOn_partialV hs (n := n + j) (by simpa [Nat.add_assoc] using hf))

/-- Mixed partials commute (second order) for a `C²` function on a set with unique derivatives
whose points are limits of interior points. -/
theorem partialV_partialU_comm {s : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s)
    (hint : s ⊆ closure (interior s)) {h : ℝ × ℝ → ℝ} (hh : ContDiffOn ℝ 2 h s) {x : ℝ × ℝ}
    (hx : x ∈ s) : partialV s (partialU s h) x = partialU s (partialV s h) x := by
  have hsymm : IsSymmSndFDerivWithinAt ℝ h s x :=
    (hh x hx).isSymmSndFDerivWithinAt (by simp) hs (hint hx) hx
  have hD : DifferentiableWithinAt ℝ (fderivWithin ℝ h s) s x :=
    ((hh.fderivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero) x hx
  have key : ∀ e : ℝ × ℝ, fderivWithin ℝ (fun y => fderivWithin ℝ h s y e) s x =
      (ContinuousLinearMap.apply ℝ ℝ e).comp (fderivWithin ℝ (fderivWithin ℝ h s) s x) := by
    intro e
    have := ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt).comp_hasFDerivWithinAt x
      hD.hasFDerivWithinAt
    exact this.fderivWithin (hs x hx)
  unfold partialU partialV
  rw [key, key]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact hsymm _ _

/-- `∂_V^j ∂_u h = ∂_u ∂_V^j h` on `s` for `h ∈ C^{j+1}(s)`. -/
theorem iterate_partialV_partialU_comm {s : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s)
    (hint : s ⊆ closure (interior s)) (j : ℕ) :
    ∀ {h : ℝ × ℝ → ℝ}, ContDiffOn ℝ (j + 1 : ℕ) h s →
      EqOn ((partialV s)^[j] (partialU s h)) (partialU s ((partialV s)^[j] h)) s := by
  induction j with
  | zero => intro h _ x _; rfl
  | succ j ih =>
    intro h hh x hx
    simp only [Function.iterate_succ_apply]
    have h2 : ContDiffOn ℝ 2 h s := hh.of_le (by norm_cast; omega)
    have hcomm : EqOn (partialV s (partialU s h)) (partialU s (partialV s h)) s :=
      fun y hy => partialV_partialU_comm hs hint h2 hy
    rw [iterate_partialV_congr j hcomm hx]
    exact ih (contDiffOn_partialV hs (n := j + 1) (by simpa [Nat.add_assoc] using hh)) hx

end CriticalCollapse.Calc
