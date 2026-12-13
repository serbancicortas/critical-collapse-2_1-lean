module

public import Mathlib
public import CriticalCollapse.Proofs.Calc.OneSide

@[expose] public section

/-!
The closed-rectangle regularity bridge for GG-GOU, independent of the wave system.
Source: L.70 (continuous iterated slice derivatives,
all words). The conclusion is `ContDiffOn`.
-/

namespace CriticalCollapse.GGGou2

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differential assembled from the two slice derivatives (GTCONT-GAPS L.70). -/
noncomputable def sliceDifferential (a b : E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

/-- GG-GOU (GTCONT-GAPS L.70): evaluation of the assembled differential. -/
@[simp] theorem sliceDifferential_apply (a b : E) (z : ℝ × ℝ) :
    sliceDifferential a b z = z.1 • a + z.2 • b := by simp [sliceDifferential]

/-- GG-GOU (GTCONT-GAPS L.70): continuous slice derivatives on a
convex product with nonempty interior give the full within-domain differential,
including at every boundary point. -/
theorem hasFDerivWithinAt_of_slices {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J)
    (hint : (interior (I ×ˢ J)).Nonempty) {f a b : ℝ × ℝ → E}
    (hf : ContinuousOn f (I ×ˢ J)) (ha : ContinuousOn a (I ×ˢ J))
    (hb : ContinuousOn b (I ×ˢ J))
    (hdu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun u => f (u, p.2)) (a p) I p.1)
    (hdv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun v => f (p.1, v)) (b p) J p.2) :
    ∀ p ∈ I ×ˢ J, HasFDerivWithinAt f (sliceDifferential (a p) (b p)) (I ×ˢ J) p := by
  have hc : ContinuousOn (fun p => sliceDifferential (a p) (b p)) (I ×ˢ J) := by
    rw [continuousOn_clm_apply]
    intro z
    simp only [sliceDifferential_apply]
    exact (ha.const_smul z.1).add (hb.const_smul z.2)
  have hInt : ∀ p ∈ interior (I ×ˢ J),
      HasFDerivAt f (sliceDifferential (a p) (b p)) p := by
    intro p hp
    have hnh : I ×ˢ J ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
    have hd1 : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun u => f (u, q.2))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (a q)) q.1 := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      rw [interior_prod_eq] at hq
      exact ((hdu q ⟨interior_subset hq.1, interior_subset hq.2⟩).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hq.1)).hasFDerivAt
    have hd2 : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun v => f (q.1, v))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (b q)) q.2 := by
      filter_upwards [isOpen_interior.mem_nhds hp] with q hq
      rw [interior_prod_eq] at hq
      exact ((hdv q ⟨interior_subset hq.1, interior_subset hq.2⟩).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hq.2)).hasFDerivAt
    have hc1 : ContinuousAt (fun q => (1 : ℝ →L[ℝ] ℝ).smulRight (a q)) p := by
      rw [continuousAt_clm_apply]
      intro z
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      exact ((ha p (interior_subset hp)).continuousAt hnh).const_smul z
    have hc2 : ContinuousAt (fun q => (1 : ℝ →L[ℝ] ℝ).smulRight (b q)) p := by
      rw [continuousAt_clm_apply]
      intro z
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      exact ((hb p (interior_subset hp)).continuousAt hnh).const_smul z
    have h := hasStrictFDerivAt_uncurry_coprod (u := p) (f := fun u v => f (u, v))
      (f₁ := fun u v => (1 : ℝ →L[ℝ] ℝ).smulRight (a (u, v)))
      (f₂ := fun u v => (1 : ℝ →L[ℝ] ℝ).smulRight (b (u, v))) hd1 hd2 hc1 hc2
    convert h.hasFDerivAt using 1
    · rfl
    · change sliceDifferential (a p) (b p) =
        ((1 : ℝ →L[ℝ] ℝ).smulRight (a p)).coprod
          ((1 : ℝ →L[ℝ] ℝ).smulRight (b p))
      apply ContinuousLinearMap.ext
      intro z
      simp [ContinuousLinearMap.coprod_apply]
  have hconv := hI.prod hJ
  exact fun p hp => Calc.hasFDerivWithinAt_of_continuousOn_extension hconv.interior
    interior_subset (by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure) hInt hf hc hp

/-- Continuous iterated slice derivatives through order `n`, in every order of the
letters `u,v` (GTCONT-GAPS L.70). Each successor records actual one-variable within
interval derivatives and applies the same condition recursively to both fields. -/
def SliceRegular (I J : Set ℝ) : ℕ → (ℝ × ℝ → E) → Prop
  | 0, f => ContinuousOn f (I ×ˢ J)
  | n + 1, f => ContinuousOn f (I ×ˢ J) ∧ ∃ a b : ℝ × ℝ → E,
      SliceRegular I J n a ∧ SliceRegular I J n b ∧
      (∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun u => f (u, p.2)) (a p) I p.1) ∧
      (∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun v => f (p.1, v)) (b p) J p.2)

/-- GG-GOU (GTCONT-GAPS L.70): slice regularity includes continuity. -/
theorem SliceRegular.continuousOn {I J : Set ℝ} {n : ℕ} {f : ℝ × ℝ → E}
    (h : SliceRegular I J n f) : ContinuousOn f (I ×ˢ J) := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

/-- GG-GOU (GTCONT-GAPS L.70): all finite orders of continuous
iterated one-variable within derivatives imply `ContDiffOn` on a convex product.
This applies in particular to every closed nondegenerate characteristic rectangle. -/
theorem contDiffOn_of_sliceRegular {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J)
    (hint : (interior (I ×ˢ J)).Nonempty) {n : ℕ} {f : ℝ × ℝ → E}
    (h : SliceRegular I J n f) : ContDiffOn ℝ n f (I ×ˢ J) := by
  induction n generalizing f with
  | zero => exact contDiffOn_zero.mpr h
  | succ n ih =>
    obtain ⟨hf, a, b, ha, hb, hdu, hdv⟩ := h
    have hda := ih ha
    have hdb := ih hb
    have hd : ContDiffOn ℝ n (fun p => sliceDifferential (a p) (b p)) (I ×ˢ J) := by
      rw [contDiffOn_clm_apply]
      intro z
      simpa using (contDiffOn_const.smul hda).add (contDiffOn_const.smul hdb)
    have hdiff := hasFDerivWithinAt_of_slices hI hJ hint hf ha.continuousOn hb.continuousOn hdu hdv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := (n : WithTop ℕ∞))
      (uniqueDiffOn_convex (hI.prod hJ) hint)).mpr
    exact ⟨by simp, _, hd, hdiff⟩

/-- GG-GOU (GTCONT-GAPS L.70): practical successor form of the
bridge, with prescribed slice derivatives already known to be `C^n`. -/
theorem contDiffOn_succ_of_slices {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J)
    (hint : (interior (I ×ˢ J)).Nonempty) {n : ℕ} {f a b : ℝ × ℝ → E}
    (hf : ContinuousOn f (I ×ˢ J)) (ha : ContDiffOn ℝ n a (I ×ˢ J))
    (hb : ContDiffOn ℝ n b (I ×ˢ J))
    (hdu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun u => f (u, p.2)) (a p) I p.1)
    (hdv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun v => f (p.1, v)) (b p) J p.2) :
    ContDiffOn ℝ (n + 1 : ℕ) f (I ×ˢ J) := by
  have hd : ContDiffOn ℝ n (fun p => sliceDifferential (a p) (b p)) (I ×ˢ J) := by
    rw [contDiffOn_clm_apply]
    intro z
    simpa using (contDiffOn_const.smul ha).add (contDiffOn_const.smul hb)
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast]
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := (n : WithTop ℕ∞))
    (uniqueDiffOn_convex (hI.prod hJ) hint)).mpr
  exact ⟨by simp, _, hd,
    hasFDerivWithinAt_of_slices hI hJ hint hf ha.continuousOn hb.continuousOn hdu hdv⟩

end CriticalCollapse.GGGou2
