module

public import Mathlib
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

/-!
# Increasing diffeomorphisms of intervals, and null reparametrisations

Carriers for graph node GT-32:
an increasing `C^m` diffeomorphism of intervals, and the chain rule for the frozen within-domain
partials under a null reparametrisation `(u, v) ↦ (f u, g v)`.
-/

namespace CriticalCollapse
namespace DoubleNull

open Set

/-- `f` is an increasing `C^m` diffeomorphism of the nondegenerate interval `I` onto the interval
`I'`, with inverse `fi C^{k+1}`
diffeomorphisms of intervals"). -/
structure IsIncrDiffeoOn (m : ℕ) (f fi : ℝ → ℝ) (I I' : Set ℝ) : Prop where
  ordConnected : I.OrdConnected
  ordConnected' : I'.OrdConnected
  nontrivial : I.Nontrivial
  mapsTo : MapsTo f I I'
  mapsTo_inv : MapsTo fi I' I
  leftInvOn : LeftInvOn fi f I
  rightInvOn : RightInvOn fi f I'
  contDiffOn : ContDiffOn ℝ m f I
  contDiffOn_inv : ContDiffOn ℝ m fi I'
  strictMonoOn : StrictMonoOn f I

namespace IsIncrDiffeoOn

variable {m : ℕ} {f fi : ℝ → ℝ} {I I' : Set ℝ}

lemma uniqueDiffOn_of_nontrivial {I : Set ℝ} (h1 : I.OrdConnected) (h2 : I.Nontrivial) :
    UniqueDiffOn ℝ I := by
  obtain ⟨a, ha, b, hb, hab⟩ := h2
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · refine uniqueDiffOn_convex h1.convex ⟨(a + b) / 2, ?_⟩
    have : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans (h1.out ha hb)
    exact interior_maximal this isOpen_Ioo ⟨by linarith, by linarith⟩
  · refine uniqueDiffOn_convex h1.convex ⟨(a + b) / 2, ?_⟩
    have : Ioo b a ⊆ I := Ioo_subset_Icc_self.trans (h1.out hb ha)
    exact interior_maximal this isOpen_Ioo ⟨by linarith, by linarith⟩

lemma uniqueDiffOn (h : IsIncrDiffeoOn m f fi I I') : UniqueDiffOn ℝ I :=
  uniqueDiffOn_of_nontrivial h.ordConnected h.nontrivial

lemma nontrivial' (h : IsIncrDiffeoOn m f fi I I') : I'.Nontrivial := by
  obtain ⟨a, ha, b, hb, hab⟩ := h.nontrivial
  refine ⟨f a, h.mapsTo ha, f b, h.mapsTo hb, fun he => hab ?_⟩
  rw [← h.leftInvOn ha, ← h.leftInvOn hb, he]

lemma uniqueDiffOn' (h : IsIncrDiffeoOn m f fi I I') : UniqueDiffOn ℝ I' :=
  uniqueDiffOn_of_nontrivial h.ordConnected' h.nontrivial'

/-- The inverse of an increasing diffeomorphism of intervals is one. -/
lemma symm (h : IsIncrDiffeoOn m f fi I I') : IsIncrDiffeoOn m fi f I' I where
  ordConnected := h.ordConnected'
  ordConnected' := h.ordConnected
  nontrivial := h.nontrivial'
  mapsTo := h.mapsTo_inv
  mapsTo_inv := h.mapsTo
  leftInvOn := h.rightInvOn
  rightInvOn := h.leftInvOn
  contDiffOn := h.contDiffOn_inv
  contDiffOn_inv := h.contDiffOn
  strictMonoOn := by
    intro y1 hy1 y2 hy2 hlt
    by_contra hle
    replace hle : fi y2 ≤ fi y1 := le_of_not_gt hle
    have := h.strictMonoOn.monotoneOn (h.mapsTo_inv hy2) (h.mapsTo_inv hy1) hle
    rw [h.rightInvOn hy1, h.rightInvOn hy2] at this
    linarith

lemma hasDerivWithinAt (h : IsIncrDiffeoOn m f fi I I') (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt f (derivWithin f I x) I x :=
  ((h.contDiffOn.differentiableOn (by exact_mod_cast (by omega : m ≠ 0))) x hx).hasDerivWithinAt

/-- `(f⁻¹)'(f x) · f'(x) = 1`. -/
lemma derivWithin_inv_mul (h : IsIncrDiffeoOn m f fi I I') (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ I) :
    derivWithin fi I' (f x) * derivWithin f I x = 1 := by
  have h1 : HasDerivWithinAt (fi ∘ f) (derivWithin fi I' (f x) * derivWithin f I x) I x :=
    (h.symm.hasDerivWithinAt hm (h.mapsTo hx)).comp x (h.hasDerivWithinAt hm hx) h.mapsTo
  have h2 : HasDerivWithinAt (fi ∘ f) 1 I x :=
    (hasDerivWithinAt_id x I).congr (fun y hy => h.leftInvOn hy) (h.leftInvOn hx)
  exact (h.uniqueDiffOn x hx).eq_deriv _ h1 h2

lemma derivWithin_pos (h : IsIncrDiffeoOn m f fi I I') (hm : 1 ≤ m) {x : ℝ} (hx : x ∈ I) :
    0 < derivWithin f I x := by
  have h0 : 0 ≤ derivWithin f I x := h.strictMonoOn.monotoneOn.derivWithin_nonneg
  have h1 := h.derivWithin_inv_mul hm hx
  rcases h0.lt_or_eq with h0 | h0
  · exact h0
  · rw [← h0, mul_zero] at h1; exact absurd h1 zero_ne_one

/-- `(f⁻¹)'(y) = 1 / f'(f⁻¹ y)`. -/
lemma derivWithin_inv_eq (h : IsIncrDiffeoOn m f fi I I') (hm : 1 ≤ m) {y : ℝ} (hy : y ∈ I') :
    derivWithin fi I' y = (derivWithin f I (fi y))⁻¹ := by
  have := h.derivWithin_inv_mul hm (h.mapsTo_inv hy)
  rw [h.rightInvOn hy] at this
  exact eq_inv_of_mul_eq_one_left this

/-- The derivative of a `C^{k+1}` diffeomorphism is `C^k`. -/
lemma contDiffOn_derivWithin {k : ℕ} (h : IsIncrDiffeoOn (k + 1) f fi I I') :
    ContDiffOn ℝ k (derivWithin f I) I :=
  h.contDiffOn.derivWithin h.uniqueDiffOn (by simp)

end IsIncrDiffeoOn

section Partials

variable {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}

/-- The `∂_u` derivative within `D` of a function of `u` only. -/
lemma partialU_comp_fst {I : Set ℝ} {c : ℝ → ℝ} {c' : ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hmaps : MapsTo Prod.fst D I) (hc : HasDerivWithinAt c c' I p.1) :
    partialU D (fun x => c x.1) p = c' ∧ partialV D (fun x => c x.1) p = 0 := by
  have hL : HasFDerivWithinAt (fun x : ℝ × ℝ => c x.1)
      (c' • ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    hc.comp_hasFDerivWithinAt p (hasFDerivWithinAt_fst) hmaps
  rw [partialU_eq_of_hasFDerivWithinAt hL hD, partialV_eq_of_hasFDerivWithinAt hL hD]
  simp

/-- The `∂_v` derivative within `D` of a function of `v` only. -/
lemma partialV_comp_snd {J : Set ℝ} {c : ℝ → ℝ} {c' : ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hmaps : MapsTo Prod.snd D J) (hc : HasDerivWithinAt c c' J p.2) :
    partialU D (fun x => c x.2) p = 0 ∧ partialV D (fun x => c x.2) p = c' := by
  have hL : HasFDerivWithinAt (fun x : ℝ × ℝ => c x.2)
      (c' • ContinuousLinearMap.snd ℝ ℝ ℝ) D p :=
    hc.comp_hasFDerivWithinAt p (hasFDerivWithinAt_snd) hmaps
  rw [partialU_eq_of_hasFDerivWithinAt hL hD, partialV_eq_of_hasFDerivWithinAt hL hD]
  simp

/-- Chain rule for the null partials under a null reparametrisation
`G(x) = (a x.1, b x.2)`: `∂_u (h ∘ G) = a' · (∂_u h) ∘ G` and `∂_v (h ∘ G) = b' · (∂_v h) ∘ G`. -/
lemma partial_comp_reparam {E : Set (ℝ × ℝ)} {I J : Set ℝ} {a b : ℝ → ℝ} {a' b' : ℝ}
    {h : ℝ × ℝ → ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hI : MapsTo Prod.fst D I) (hJ : MapsTo Prod.snd D J)
    (hmaps : MapsTo (fun x : ℝ × ℝ => (a x.1, b x.2)) D E)
    (ha : HasDerivWithinAt a a' I p.1) (hb : HasDerivWithinAt b b' J p.2)
    (hh : DifferentiableWithinAt ℝ h E (a p.1, b p.2)) :
    partialU D (fun x => h (a x.1, b x.2)) p = a' * partialU E h (a p.1, b p.2) ∧
    partialV D (fun x => h (a x.1, b x.2)) p = b' * partialV E h (a p.1, b p.2) := by
  have h1 : HasFDerivWithinAt (fun x : ℝ × ℝ => a x.1)
      (a' • ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    ha.comp_hasFDerivWithinAt p (hasFDerivWithinAt_fst) hI
  have h2 : HasFDerivWithinAt (fun x : ℝ × ℝ => b x.2)
      (b' • ContinuousLinearMap.snd ℝ ℝ ℝ) D p :=
    hb.comp_hasFDerivWithinAt p (hasFDerivWithinAt_snd) hJ
  have hG := h1.prodMk h2
  have hc : HasFDerivWithinAt (fun x => h (a x.1, b x.2)) _ D p :=
    hh.hasFDerivWithinAt.comp p hG hmaps
  have e1 : (a' • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b' • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 : ℝ), (0 : ℝ)) = a' • ((1 : ℝ), (0 : ℝ)) := by simp
  have e2 : (a' • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b' • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((0 : ℝ), (1 : ℝ)) = b' • ((0 : ℝ), (1 : ℝ)) := by simp
  refine ⟨?_, ?_⟩
  · rw [partialU_eq_of_hasFDerivWithinAt hc hD, ContinuousLinearMap.comp_apply, e1, map_smul,
      smul_eq_mul]
    rfl
  · rw [partialV_eq_of_hasFDerivWithinAt hc hD, ContinuousLinearMap.comp_apply, e2, map_smul,
      smul_eq_mul]
    rfl

end Partials

end DoubleNull
end CriticalCollapse
