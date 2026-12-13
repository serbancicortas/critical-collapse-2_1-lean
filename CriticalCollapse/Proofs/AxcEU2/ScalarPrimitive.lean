module

public import CriticalCollapse.Proofs.AxcEU.ClosedOneForm
public import CriticalCollapse.Proofs.AxcEU.WithinPartials

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcEU AxcLip AxcK3Verified Set MeasureTheory

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.339):
the scalar closed one-form has path-independent integrals up to y=0,
by continuity and the positive-strip rectangle identity. -/
theorem closedForm_path {η x y : ℝ} {P Q H : ℝ × ℝ → ℝ}
    (hη : 0 < η) (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η)
    (hP : ContinuousOn P (quadrant η)) (hQ : ContinuousOn Q (quadrant η))
    (hH : ContinuousOn H (quadrant η \ {(0, 0)}))
    (hdP : ∀ z ∈ quadrant η \ {(0, 0)},
      HasDerivWithinAt (fun t => P (z.1, t)) (H z) (Icc 0 η) z.2)
    (hdQ : ∀ z ∈ quadrant η \ {(0, 0)},
      HasDerivWithinAt (fun t => Q (t, z.2)) (-H z) (Icc 0 η) z.1) :
    primitiveX P (x, y) - primitiveX P (x, 0) =
      primitiveY Q (0, y) - primitiveY Q (x, y) := by
  by_cases hy0 : y = 0
  · simp [hy0, primitiveY]
  have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
  let F := fun t => Q (0, t) - Q (x, t)
  have hc0 : ContinuousOn (fun t => Q (0, t)) (Icc 0 η) :=
    hQ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨⟨le_rfl, hη.le⟩, ht⟩)
  have hcx : ContinuousOn (fun t => Q (x, t)) (Icc 0 η) :=
    hQ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx, ht⟩)
  have hcF : ContinuousOn F (Icc 0 η) := hc0.sub hcx
  have hn : (Icc (0 : ℝ) η).Nontrivial :=
    ⟨0, ⟨le_rfl, hη.le⟩, η, ⟨hη.le, le_rfl⟩, hη.ne⟩
  have hprimF := (Gt05b.gt34_primitive_interval ordConnected_Icc hn ⟨le_rfl, hη.le⟩
    (contDiffOn_zero.mpr hcF)).1.continuousOn
  have hPprim := primitiveX_continuousOn_closed hη.le hP
  have hleft : ContinuousOn (fun l => primitiveX P (x, y) - primitiveX P (x, l)) (Icc 0 y) :=
    continuousOn_const.sub (hPprim.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩))
  have hright : ContinuousOn (fun l => ∫ t in l..y, F t) (Icc 0 y) := by
    apply ((continuousOn_const (c := ∫ t in (0 : ℝ)..y, F t)).sub
      (hprimF.mono (Icc_subset_Icc_right hy.2))).congr
    intro l hl
    have h1 := (hcF.mono (Icc_subset_Icc_right (hl.2.trans hy.2))).intervalIntegrable_of_Icc (μ := volume) hl.1
    have h2 := (hcF.mono (Icc_subset_Icc hl.1 hy.2)).intervalIntegrable_of_Icc (μ := volume) hl.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    change (∫ t in l..y, F t) = (∫ t in (0 : ℝ)..y, F t) - ∫ t in (0 : ℝ)..l, F t
    linarith
  have heq : EqOn (fun l => primitiveX P (x, y) - primitiveX P (x, l))
      (fun l => ∫ t in l..y, F t) (Ioc 0 y) := by
    intro l hl
    exact closedForm_rectangle hη hx hl.1 hl.2 hy.2 hP hQ hH hdP hdQ
  have hfull := heq.of_subset_closure hleft hright Ioc_subset_Icc_self (by
    rw [closure_Ioc (ne_of_lt hypos)])
  have hh := hfull (show (0 : ℝ) ∈ Icc 0 y from ⟨le_rfl, hy.1⟩)
  have hi0 := (hc0.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc (μ := volume) hy.1
  have hix := (hcx.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc (μ := volume) hy.1
  change _ = ∫ t in (0 : ℝ)..y, (Q (0, t) - Q (x, t)) at hh
  rw [intervalIntegral.integral_sub hi0 hix] at hh
  exact hh

/-- Integration of the scalar one-form, CTMAIN-ORDER §B.4 L.339,
with any prescribed common scalar corner value. -/
noncomputable def scalarPrimitive (P Q : ℝ × ℝ → ℝ) (corner : ℝ) (z : ℝ × ℝ) : ℝ :=
  corner + primitiveY Q (0, z.2) - primitiveX P z

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.339):
a continuous closed scalar transport one-form has a C1 primitive on the
closed quadrant with frozen partialU=-P and partialV=Q. -/
theorem scalarPrimitive_C1 {η corner : ℝ} {P Q H : ℝ × ℝ → ℝ}
    (hη : 0 < η) (hP : ContinuousOn P (quadrant η)) (hQ : ContinuousOn Q (quadrant η))
    (hH : ContinuousOn H (quadrant η \ {(0, 0)}))
    (hdP : ∀ z ∈ quadrant η \ {(0, 0)},
      HasDerivWithinAt (fun t => P (z.1, t)) (H z) (Icc 0 η) z.2)
    (hdQ : ∀ z ∈ quadrant η \ {(0, 0)},
      HasDerivWithinAt (fun t => Q (t, z.2)) (-H z) (Icc 0 η) z.1) :
    ContDiffOn ℝ 1 (scalarPrimitive P Q corner) (quadrant η) ∧
      EqOn (partialU (quadrant η) (scalarPrimitive P Q corner)) (fun z => -P z) (quadrant η) ∧
      EqOn (partialV (quadrant η) (scalarPrimitive P Q corner)) Q (quadrant η) := by
  have hvertical : ∀ z ∈ quadrant η, scalarPrimitive P Q corner z =
      corner - primitiveX P (z.1, 0) + primitiveY Q z := by
    intro z hz
    have hh := closedForm_path hη hz.1 hz.2 hP hQ hH hdP hdQ
    change primitiveX P z - primitiveX P (z.1, 0) = primitiveY Q (0, z.2) - primitiveY Q z at hh
    dsimp only [scalarPrimitive]
    linarith
  have hx : ∀ z ∈ quadrant η, HasDerivWithinAt
      (fun x => scalarPrimitive P Q corner (x, z.2)) (-P z) (Icc 0 η) z.1 := by
    intro z hz
    have hc := hP.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, hz.2⟩)
    have hd := (primitive_hasDerivWithinAt hη.le hz.1 (hc.intervalIntegrable_of_Icc (μ := volume) hη.le)
      (hc z.1 hz.1)).const_sub (corner + primitiveY Q (0, z.2))
    exact hd
  have hy : ∀ z ∈ quadrant η, HasDerivWithinAt
      (fun y => scalarPrimitive P Q corner (z.1, y)) (Q z) (Icc 0 η) z.2 := by
    intro z hz
    have hc := hQ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hz.1, ht⟩)
    have hd := (primitive_hasDerivWithinAt hη.le hz.2 (hc.intervalIntegrable_of_Icc (μ := volume) hη.le)
      (hc z.2 hz.2)).const_add (corner - primitiveX P (z.1, 0))
    exact hd.congr_of_mem (fun y hy => hvertical (z.1, y) ⟨hz.1, hy⟩) hz.2
  have hder (z : ℝ × ℝ) (hz : z ∈ quadrant η) :
      HasFDerivWithinAt (scalarPrimitive P Q corner)
        ((-P z) • ContinuousLinearMap.fst ℝ ℝ ℝ + Q z • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (quadrant η) z := hasFDerivWithinAt_of_partials hz hx (hP.neg z hz) (hy z hz)
  have hud := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffOn ℝ ((0 : WithTop ENat) + 1) (scalarPrimitive P Q corner) (quadrant η)
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (𝕜 := ℝ) (f := scalarPrimitive P Q corner) (s := quadrant η) (n := 0) hud).mpr
    refine ⟨by simp, _, contDiffOn_zero.mpr ?_, hder⟩
    exact (hP.neg.smul continuousOn_const).add (hQ.smul continuousOn_const)
  · intro z hz
    change fderivWithin ℝ (scalarPrimitive P Q corner) (quadrant η) z (1, 0) = _
    rw [(hder z hz).fderivWithin (hud z hz)]
    simp
  · intro z hz
    change fderivWithin ℝ (scalarPrimitive P Q corner) (quadrant η) z (0, 1) = _
    rw [(hder z hz).fderivWithin (hud z hz)]
    simp

end CriticalCollapse.AxcEU2
