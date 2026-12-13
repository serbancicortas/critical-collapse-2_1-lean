module

public import CriticalCollapse.Proofs.Slab266.Edges
public import CriticalCollapse.Proofs.LocRi191.StripWidth

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Ap263 DoubleNull LocRi191 Gt10Fix169

/-- Graph node GT-CONT-SLAB, norm conversion:
each of the three source triple norms is bounded by the component C1 sum. -/
theorem gtContSlab_tripleBounds (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ‖(r p,Real.log (Ω p),φ p)‖ ≤ firstOrderSize D Ω r φ p ∧
    ‖(partialU D r p,partialU D (fun q => Real.log (Ω q)) p,partialU D φ p)‖ ≤
      firstOrderSize D Ω r φ p ∧
    ‖(partialV D r p,partialV D (fun q => Real.log (Ω q)) p,partialV D φ p)‖ ≤
      firstOrderSize D Ω r φ p := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  unfold firstOrderSize
  repeat' constructor
  all_goals linarith [abs_nonneg (r p),abs_nonneg (Real.log (Ω p)),abs_nonneg (φ p),
    abs_nonneg (partialU D r p),abs_nonneg (partialU D (fun q => Real.log (Ω q)) p),
    abs_nonneg (partialU D φ p),abs_nonneg (partialV D r p),
    abs_nonneg (partialV D (fun q => Real.log (Ω q)) p),abs_nonneg (partialV D φ p)]

/-- Graph node GT-CONT-SLAB, norm conversion:
both the trace and its within-interval derivative have norm at most the
ambient component C1 sum on every contained u edge. -/
theorem gtContSlab_traceNormU {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {I : Set ℝ} {v : ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hI : UniqueDiffOn ℝ I)
    (hsub : ∀ u ∈ I, (u,v) ∈ D) :
    ∀ u ∈ I,
      ‖(r (u,v),Real.log (Ω (u,v)),φ (u,v))‖ ≤ firstOrderSize D Ω r φ (u,v) ∧
      ‖derivWithin (fun u => (r (u,v),Real.log (Ω (u,v)),φ (u,v))) I u‖ ≤
        firstOrderSize D Ω r φ (u,v) := by
  have hr := hs.2.2.2.1.differentiableOn (by exact_mod_cast Nat.succ_ne_zero k)
  have hw := (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).differentiableOn
    (by exact_mod_cast (by have := hs.1; omega : k ≠ 0))
  have hf := hs.2.2.2.2.1.differentiableOn
    (by exact_mod_cast (by have := hs.1; omega : k ≠ 0))
  intro u hu
  have hd := (sliceU (hr _ (hsub u hu)) hsub).prodMk
    ((sliceU (hw _ (hsub u hu)) hsub).prodMk (sliceU (hf _ (hsub u hu)) hsub))
  rw [hd.derivWithin (hI u hu)]
  exact ⟨(gtContSlab_tripleBounds D Ω r φ (u,v)).1,
    (gtContSlab_tripleBounds D Ω r φ (u,v)).2.1⟩

/-- Graph node GT-CONT-SLAB, norm conversion:
the corresponding trace and derivative bounds on a contained xi edge. -/
theorem gtContSlab_traceNormV {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {I : Set ℝ} {u : ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hI : UniqueDiffOn ℝ I)
    (hsub : ∀ v ∈ I, (u,v) ∈ D) :
    ∀ v ∈ I,
      ‖(r (u,v),Real.log (Ω (u,v)),φ (u,v))‖ ≤ firstOrderSize D Ω r φ (u,v) ∧
      ‖derivWithin (fun v => (r (u,v),Real.log (Ω (u,v)),φ (u,v))) I v‖ ≤
        firstOrderSize D Ω r φ (u,v) := by
  have hr := hs.2.2.2.1.differentiableOn (by exact_mod_cast Nat.succ_ne_zero k)
  have hw := (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).differentiableOn
    (by exact_mod_cast (by have := hs.1; omega : k ≠ 0))
  have hf := hs.2.2.2.2.1.differentiableOn
    (by exact_mod_cast (by have := hs.1; omega : k ≠ 0))
  intro v hv
  have hd := (sliceV (hr _ (hsub v hv)) hsub).prodMk
    ((sliceV (hw _ (hsub v hv)) hsub).prodMk (sliceV (hf _ (hsub v hv)) hsub))
  rw [hd.derivWithin (hI v hv)]
  exact ⟨(gtContSlab_tripleBounds D Ω r φ (u,v)).1,
    (gtContSlab_tripleBounds D Ω r φ (u,v)).2.2⟩

/-- Graph node GT-CONT-SLAB, GT-10 input:
the uniform ambient C1 estimate bounds the literal landed Goursat data norm
on the two contained data edges. -/
theorem gtContSlab_dataNorm {k : ℕ} {Λ l t b h C : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hu : l < t) (hv : b < h)
    (hB : ∀ u ∈ Icc l t, (u,b) ∈ D ∧ firstOrderSize D Ω r φ (u,b) ≤ C)
    (hL : ∀ v ∈ Icc b h, (t,v) ∈ D ∧ firstOrderSize D Ω r φ (t,v) ≤ C) :
    gt10DataNorm t l b h
      (fun u => (r (u,b),Real.log (Ω (u,b)),φ (u,b)))
      (fun v => (r (t,v),Real.log (Ω (t,v)),φ (t,v))) ≤ C := by
  have hb := gtContSlab_traceNormU hs (uniqueDiffOn_Icc hu) (fun u hu => (hB u hu).1)
  have hl := gtContSlab_traceNormV hs (uniqueDiffOn_Icc hv) (fun v hv => (hL v hv).1)
  apply gt23_dataNorm_upper
  · intro u hum
    have hum : u ∈ Icc l t := by simpa only [uIcc_of_ge hu.le] using hum
    exact (hb u hum).1.trans (hB u hum).2
  · intro u hum
    simp only [uIcc_of_ge hu.le] at hum ⊢
    exact (hb u hum).2.trans (hB u hum).2
  · intro v hvm
    have hvm : v ∈ Icc b h := by simpa only [uIcc_of_le hv.le] using hvm
    exact (hl v hvm).1.trans (hL v hvm).2
  · intro v hvm
    simp only [uIcc_of_le hv.le] at hvm ⊢
    exact (hl v hvm).2.trans (hL v hvm).2

end CriticalCollapse.Slab266
