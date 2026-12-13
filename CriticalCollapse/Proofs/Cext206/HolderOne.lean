module

public import CriticalCollapse.Proofs.CtxGs187.OneTools
public import CriticalCollapse.Proofs.CextO2.ConeHolder

@[expose] public section
namespace CriticalCollapse.Cext206
open Set ZClass CextO2
open scoped ENNReal

/-- Graph node CTX-GC, interval calculus:
a within-interval C¹ function has finite β seminorm for every β≤1. -/
theorem ctxGc_c1_holder_finite {a b β : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hβ : β ≤ 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    holderSemi1 β (Icc a b) f < ⊤ := by
  have hI := uniqueDiffOn_Icc hab
  have hdf : ContDiffOn ℝ 0 (derivWithin f (Icc a b)) (Icc a b) := hf.derivWithin hI (by norm_num)
  have hc := hdf.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact (CtxGs187.holderSemi1_le_of_deriv_bound hβ (le_max_left 0 B)
    (fun t ht => (hf.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs] using (hB t ht).trans (le_max_right 0 B))).trans_lt
      ENNReal.ofReal_lt_top

/-- Graph node CTX-GC, interval Hölder algebra:
finite β seminorms of two continuous functions on a compact set give a
finite β seminorm for their product. -/
theorem ctxGc_holder_mul_finite {I : Set ℝ} {β : ℝ} {f g : ℝ → ℝ}
    (hcpt : IsCompact I) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hF : holderSemi1 β I f < ⊤) (hG : holderSemi1 β I g < ⊤) :
    holderSemi1 β I (fun t => f t*g t) < ⊤ := by
  obtain ⟨B,hB⟩ := hcpt.exists_bound_of_continuousOn hf
  obtain ⟨C,hC⟩ := hcpt.exists_bound_of_continuousOn hg
  apply lt_of_le_of_lt (b := ENNReal.ofReal
    (max 0 B*(holderSemi1 β I g).toReal+(holderSemi1 β I f).toReal*max 0 C)) _ ENNReal.ofReal_lt_top
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy hxy
  exact holder_product_pair
    (by simpa only [Real.norm_eq_abs] using (hB x hx).trans (le_max_right 0 B))
    (by simpa only [Real.norm_eq_abs] using (hC y hy).trans (le_max_right 0 C))
    (abs_sub_le_holderSemi1 hF.ne hx hy) (abs_sub_le_holderSemi1 hG.ne hx hy)
    (le_max_left 0 B) (le_max_left 0 C)

/-- Graph node CTX-GC, interval Hölder algebra:
finite β seminorms are closed under addition. -/
theorem ctxGc_holder_add_finite {I : Set ℝ} {β : ℝ} {f g : ℝ → ℝ}
    (hF : holderSemi1 β I f < ⊤) (hG : holderSemi1 β I g < ⊤) :
    holderSemi1 β I (fun t => f t+g t) < ⊤ := by
  apply lt_of_le_of_lt (b := ENNReal.ofReal
    ((holderSemi1 β I f).toReal+(holderSemi1 β I g).toReal)) _ ENNReal.ofReal_lt_top
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy hxy
  calc |f x+g x-(f y+g y)| = |(f x-f y)+(g x-g y)| := by congr 1; ring
    _ ≤ |f x-f y|+|g x-g y| := abs_add_le _ _
    _ ≤ _ := by
      have hf := abs_sub_le_holderSemi1 hF.ne hx hy
      have hg := abs_sub_le_holderSemi1 hG.ne hx hy
      nlinarith

/-- Graph node CTX-GC, interval composition:
a finite Hölder seminorm remains finite under a Lipschitz change of
interval coordinates. -/
theorem ctxGc_holder_comp_finite {I J : Set ℝ} {β L : ℝ} {f g : ℝ → ℝ}
    (hβ : 0 ≤ β) (hL : 0 ≤ L) (hmap : MapsTo g I J)
    (hlip : ∀ x ∈ I, ∀ y ∈ I, |g x-g y| ≤ L*|x-y|)
    (hf : holderSemi1 β J f < ⊤) : holderSemi1 β I (f ∘ g) < ⊤ := by
  apply lt_of_le_of_lt (b := ENNReal.ofReal ((holderSemi1 β J f).toReal*L^β)) _ ENNReal.ofReal_lt_top
  apply holderSemi1_le_of_pair_bound
  intro x hx y hy hxy
  calc |f (g x)-f (g y)| ≤ (holderSemi1 β J f).toReal*|g x-g y|^β :=
      abs_sub_le_holderSemi1 hf.ne (hmap hx) (hmap hy)
    _ ≤ (holderSemi1 β J f).toReal*(L*|x-y|)^β := by gcongr; exact hlip x hx y hy
    _ = _ := by rw [Real.mul_rpow hL (abs_nonneg _)]; ring

end CriticalCollapse.Cext206
