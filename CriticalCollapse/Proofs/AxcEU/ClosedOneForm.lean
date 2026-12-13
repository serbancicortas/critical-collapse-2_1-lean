module

public import CriticalCollapse.Proofs.AxcEU.PrimitiveDerivative
public import CriticalCollapse.Proofs.AxcLip.PrimitiveContinuity

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.339):
a horizontal primitive of a continuous field on the compact quadrant is
jointly continuous, regardless of values assigned outside the quadrant. -/
theorem primitiveX_continuousOn_closed {η : ℝ} (hη : 0 ≤ η) {P : ℝ × ℝ → ℝ}
    (hP : ContinuousOn P (quadrant η)) : ContinuousOn (primitiveX P) (quadrant η) := by
  classical
  let g := (quadrant η).indicator P
  have hmeas : Measurable g := by
    convert hP.measurable_piecewise
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) (quadrant η)ᶜ)
      (measurableSet_Icc.prod measurableSet_Icc) using 1
    funext z
    by_cases hz : z ∈ quadrant η <;> simp [g, Set.piecewise, hz]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hP
  have hg : ∀ z, |g z| ≤ max M 0 := by
    intro z
    by_cases hz : z ∈ quadrant η
    · simpa only [g, indicator_of_mem hz, Real.norm_eq_abs] using (hM z hz).trans (le_max_left _ _)
    · simp only [g, indicator_of_notMem hz, abs_zero]
      exact le_max_right _ _
  have hc : ContinuousOn g (quadrant η \ {(0, 0)}) :=
    (hP.mono sdiff_subset).congr (fun _ hz => indicator_of_mem hz.1 P)
  apply (primitiveX_continuousOn hη hmeas hc hg).congr
  intro z hz
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hz.1.1] at ht
  exact (indicator_of_mem (show (t, z.2) ∈ quadrant η from
    ⟨⟨ht.1, ht.2.trans hz.1.2⟩, hz.2⟩) P).symm

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338-L.339):
closedness of the scalar one-form gives path independence on every
rectangle with positive lower y edge, by one-dimensional FTC and Fubini. -/
theorem closedForm_rectangle {η x l u : ℝ} {P Q H : ℝ × ℝ → ℝ}
    (_hη : 0 < η) (hx : x ∈ Icc 0 η) (hl : 0 < l) (hlu : l ≤ u) (hu : u ≤ η)
    (hP : ContinuousOn P (quadrant η)) (hQ : ContinuousOn Q (quadrant η))
    (hH : ContinuousOn H (quadrant η \ {(0, 0)}))
    (hdP : ∀ z ∈ quadrant η \ {(0, 0)},
      HasDerivWithinAt (fun y => P (z.1, y)) (H z) (Icc 0 η) z.2)
    (hdQ : ∀ z ∈ quadrant η \ {(0, 0)},
      HasDerivWithinAt (fun s => Q (s, z.2)) (-H z) (Icc 0 η) z.1) :
    primitiveX P (x, u) - primitiveX P (x, l) =
      ∫ t in l..u, (Q (0, t) - Q (x, t)) := by
  have hbox : Icc (0 : ℝ) x ×ˢ Icc l u ⊆ quadrant η \ {(0, 0)} := by
    intro z hz
    exact ⟨⟨⟨hz.1.1, hz.1.2.trans hx.2⟩, ⟨hl.le.trans hz.2.1, hz.2.2.trans hu⟩⟩,
      fun he => (hl.trans_le hz.2.1).ne' (congrArg Prod.snd he)⟩
  have hHbox := hH.mono hbox
  have hHint : IntegrableOn (Function.uncurry (fun s t => H (s, t)))
      (uIoc 0 x ×ˢ uIoc l u) :=
    (hHbox.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (by
      rw [uIoc_of_le hx.1, uIoc_of_le hlu]
      exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap : (∫ s in (0 : ℝ)..x, ∫ t in l..u, H (s, t)) =
      ∫ t in l..u, ∫ s in (0 : ℝ)..x, H (s, t) := by
    exact intervalIntegral_intervalIntegral_swap hHint
  have hpy : ∀ s ∈ Icc 0 x, (∫ t in l..u, H (s, t)) = P (s, u) - P (s, l) := by
    intro s hs
    have hm : MapsTo (fun t : ℝ => (s, t)) (Icc l u) (quadrant η) :=
      fun _ ht => (hbox ⟨hs, ht⟩).1
    have hc := hP.comp (continuous_const.prodMk continuous_id).continuousOn hm
    have hi := (hHbox.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hs, ht⟩)).intervalIntegrable_of_Icc (μ := volume) hlu
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu hc _ hi
    intro t ht
    exact (hdP (s, t) (hbox ⟨hs, ⟨ht.1.le, ht.2.le⟩⟩)).hasDerivAt
      (Icc_mem_nhds (hl.trans ht.1) (ht.2.trans_le hu))
  have hqx : ∀ t ∈ Icc l u, (∫ s in (0 : ℝ)..x, H (s, t)) = Q (0, t) - Q (x, t) := by
    intro t ht
    have hm : MapsTo (fun s : ℝ => (s, t)) (Icc 0 x) (quadrant η) :=
      fun _ hs => (hbox ⟨hs, ht⟩).1
    have hc := hQ.comp (continuous_id.prodMk continuous_const).continuousOn hm
    have hi := (hHbox.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨hs, ht⟩)).intervalIntegrable_of_Icc (μ := volume) hx.1
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hc
      (fun s hs => (hdQ (s, t) (hbox ⟨⟨hs.1.le, hs.2.le⟩, ht⟩)).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2))) hi.neg
    rw [intervalIntegral.integral_neg] at he
    dsimp only [Function.comp_def, id_eq] at he
    linarith
  have hpi (t : ℝ) (ht : t ∈ Icc 0 η) : IntervalIntegrable (fun s => P (s, t)) volume 0 x :=
    (hP.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨⟨hs.1, hs.2.trans hx.2⟩, ht⟩)).intervalIntegrable_of_Icc (μ := volume) hx.1
  calc
    _ = ∫ s in (0 : ℝ)..x, (P (s, u) - P (s, l)) :=
      (intervalIntegral.integral_sub (hpi u ⟨hl.le.trans hlu, hu⟩) (hpi l ⟨hl.le, hlu.trans hu⟩)).symm
    _ = ∫ s in (0 : ℝ)..x, ∫ t in l..u, H (s, t) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hx.1] at hs
      exact (hpy s hs).symm
    _ = ∫ t in l..u, ∫ s in (0 : ℝ)..x, H (s, t) := hswap
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hlu] at ht
      exact hqx t ht

end CriticalCollapse.AxcEU
