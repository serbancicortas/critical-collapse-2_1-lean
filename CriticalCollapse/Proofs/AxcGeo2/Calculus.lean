module

public import CriticalCollapse.Proofs.AxcK3.Geometry
public import CriticalCollapse.Proofs.Ext.SchwarzPeano

@[expose] public section

namespace CriticalCollapse.AxcGeo2

open Set MeasureTheory Filter Topology AxcK3Verified

/-- Graph node GT-AXC#if-form: within-quadrant first derivatives of a classical C1 field, used in
CTMAIN-ORDER §B.1 L.217-L.235. -/
theorem c1_slice_x {η : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η)) {x y : ℝ}
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    HasDerivWithinAt (fun t => f (t, y)) (partialU (quadrant η) f (x, y))
      (Icc 0 η) x := by
  have hd := (hf.differentiableOn (by norm_num) (x, y) ⟨hx, hy⟩).hasFDerivWithinAt
  apply hd.comp_hasDerivWithinAt (f := fun t : ℝ => (t, y)) x
  · exact (hasDerivWithinAt_id x (Icc 0 η)).prodMk
      (hasDerivWithinAt_const x (Icc 0 η) y)
  · exact fun _ ht => ⟨ht, hy⟩

/-- Graph node GT-AXC#if-form: within-quadrant second-coordinate slice derivative, CTMAIN-ORDER
§B.1 L.217-L.235, with the frozen partialV convention. -/
theorem c1_slice_y {η : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η)) {x y : ℝ}
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    HasDerivWithinAt (fun t => f (x, t)) (partialV (quadrant η) f (x, y))
      (Icc 0 η) y := by
  exact (hf.differentiableOn (by norm_num) (x, y) ⟨hx, hy⟩).hasFDerivWithinAt.comp_hasDerivWithinAt y
    ((hasDerivWithinAt_const y (Icc 0 η) x).prodMk (hasDerivWithinAt_id y (Icc 0 η)))
    (fun _ ht => ⟨hx, ht⟩)

/-- Graph node GT-AXC#if-form: continuity of first-coordinate derivatives of C1 fields on the closed
quadrant, CTMAIN-ORDER §B.2 steps 1-5 L.242-L.247. -/
theorem c1_partialU_continuous {η : ℝ} (hη : 0 < η) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η)) :
    ContinuousOn (partialU (quadrant η) f) (quadrant η) :=
  (hf.continuousOn_fderivWithin ((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη))
    (by norm_num)).clm_apply continuousOn_const

/-- Graph node GT-AXC#if-form: continuity of second-coordinate derivatives of C1 fields on the closed
quadrant, CTMAIN-ORDER §B.2 steps 1-5 L.242-L.247. -/
theorem c1_partialV_continuous {η : ℝ} (hη : 0 < η) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η)) :
    ContinuousOn (partialV (quadrant η) f) (quadrant η) :=
  (hf.continuousOn_fderivWithin ((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη))
    (by norm_num)).clm_apply continuousOn_const

/-- The two permissible orders of the mixed equation on a closed quadrant
away from its corner, CTMAIN-ORDER §B.1 L.235 and review C-3.
The displayed source g is continuous there; no second Frechet derivative
of f is required. -/
def MixedEquation (η : ℝ) (f g : ℝ × ℝ → ℝ) : Prop :=
  (∀ z ∈ quadrant η \ {(0, 0)}, HasDerivWithinAt
    (fun t => partialV (quadrant η) f (t, z.2)) (g z) (Icc 0 η) z.1) ∨
  (∀ z ∈ quadrant η \ {(0, 0)}, HasDerivWithinAt
    (fun t => partialU (quadrant η) f (z.1, t)) (g z) (Icc 0 η) z.2)

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 5, L.247;
review C-3): Schwarz-Peano recovers the horizontal derivative of partialV
in the interior of each horizontal slice, including y=0 and y=eta. -/
theorem mixedEquation_x {η : ℝ} (hη : 0 < η) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η))
    (hg : ContinuousOn g (quadrant η \ {(0, 0)})) (hm : MixedEquation η f g)
    {x y : ℝ} (hx : x ∈ Ioo 0 η) (hy : y ∈ Icc 0 η) :
    HasDerivAt (fun t => partialV (quadrant η) f (t, y)) (g (x, y)) x := by
  have hxn : x ∈ Icc 0 η := ⟨hx.1.le, hx.2.le⟩
  rcases hm with hm | hm
  · exact (hm (x, y) ⟨⟨hxn, hy⟩, by simp [ne_of_gt hx.1]⟩).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  · let I := Icc (x / 2) η
    have hsub : I ×ˢ Icc 0 η ⊆ quadrant η \ {(0, 0)} := by
      intro z hz
      refine ⟨⟨⟨by dsimp [I] at hz; linarith [hz.1.1, hx.1], hz.1.2⟩, hz.2⟩, ?_⟩
      have hp : 0 < z.1 := by dsimp [I] at hz; linarith [hz.1.1, hx.1]
      simpa using (show z ≠ (0, 0) from fun he => by simpa [he] using hp.ne')
    have hs := Ext.schwarzPeano_rect_on (I := I) (J := Icc 0 η)
      ordConnected_Icc ordConnected_Icc (show (Icc (0 : ℝ) η).Nontrivial from ⟨0, ⟨le_rfl, hη.le⟩, η, ⟨hη.le, le_rfl⟩, hη.ne⟩)
      (fun z hz => (c1_slice_x hf (hsub hz).1.1 (hsub hz).1.2).mono
        (fun t ht => ⟨by dsimp [I] at ht; linarith [ht.1, hx.1], ht.2⟩))
      (fun z hz => c1_slice_y hf (hsub hz).1.1 (hsub hz).1.2)
      (fun z hz => hm z (hsub hz)) (hg.mono hsub)
    exact (hs (x, y) ⟨⟨by dsimp [I]; linarith [hx.1], hx.2.le⟩, hy⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hx.1] : x / 2 < x) hx.2)

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 5, L.247;
review C-3): Schwarz-Peano also recovers the vertical derivative of partialU
in the interior of every vertical slice, including x=0 and x=eta. -/
theorem mixedEquation_y {η : ℝ} (hη : 0 < η) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η))
    (hg : ContinuousOn g (quadrant η \ {(0, 0)})) (hm : MixedEquation η f g)
    {x y : ℝ} (hx : x ∈ Icc 0 η) (hy : y ∈ Ioo 0 η) :
    HasDerivAt (fun t => partialU (quadrant η) f (x, t)) (g (x, y)) y := by
  have hyn : y ∈ Icc 0 η := ⟨hy.1.le, hy.2.le⟩
  rcases hm with hm | hm
  · let I := Icc (y / 2) η
    have hsub : ∀ z ∈ I ×ˢ Icc 0 η, (z.2, z.1) ∈ quadrant η \ {(0, 0)} := by
      intro z hz
      refine ⟨⟨hz.2, ⟨by dsimp [I] at hz; linarith [hz.1.1, hy.1], hz.1.2⟩⟩, ?_⟩
      have hp : 0 < z.1 := by dsimp [I] at hz; linarith [hz.1.1, hy.1]
      simp only [mem_singleton_iff, Prod.mk.injEq, not_and]
      intro _ he
      linarith
    have hs := Ext.schwarzPeano_rect_on (I := I) (J := Icc 0 η)
      (f := fun z => f (z.2, z.1))
      (fx := fun z => partialV (quadrant η) f (z.2, z.1))
      (fy := fun z => partialU (quadrant η) f (z.2, z.1))
      (fyx := fun z => g (z.2, z.1))
      ordConnected_Icc ordConnected_Icc (show (Icc (0 : ℝ) η).Nontrivial from ⟨0, ⟨le_rfl, hη.le⟩, η, ⟨hη.le, le_rfl⟩, hη.ne⟩)
      (fun z hz => (c1_slice_y hf (hsub z hz).1.1 (hsub z hz).1.2).mono
        (fun t ht => ⟨by dsimp [I] at ht; linarith [ht.1, hy.1], ht.2⟩))
      (fun z hz => c1_slice_x hf (hsub z hz).1.1 (hsub z hz).1.2)
      (fun z hz => hm (z.2, z.1) (hsub z hz))
      (hg.comp (continuous_snd.prodMk continuous_fst).continuousOn hsub)
    exact (hs (y, x) ⟨⟨by dsimp [I]; linarith [hy.1], hy.2.le⟩, hx⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hy.1] : y / 2 < y) hy.2)
  · exact (hm (x, y) ⟨⟨hx, hyn⟩, by simp [ne_of_gt hy.1]⟩).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 steps 2-3, L.243-L.244):
a continuous mixed source integrates to the rectangular increment. The
mixed derivative may initially exist in either order. -/
theorem integral_mixed_rectangle {η : ℝ} (hη : 0 < η) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η)) (hg : ContinuousOn g (quadrant η))
    (hm : MixedEquation η f g) {x y : ℝ}
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    (∫ s in (0 : ℝ)..x, ∫ t in (0 : ℝ)..y, g (s, t)) =
      f (x, y) - f (x, 0) - f (0, y) + f (0, 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.le⟩
  have hcu := c1_partialU_continuous hη hf
  have hi : ∀ s ∈ Icc 0 η, (∫ t in (0 : ℝ)..y, g (s, t)) =
      partialU (quadrant η) f (s, y) - partialU (quadrant η) f (s, 0) := by
    intro s hs
    have hmap : MapsTo (fun t : ℝ => (s, t)) (Icc 0 y) (quadrant η) :=
      fun t ht => ⟨hs, ⟨ht.1, ht.2.trans hy.2⟩⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
      (hcu.comp (continuous_const.prodMk continuous_id).continuousOn hmap)
      (fun t ht => mixedEquation_y hη hf (hg.mono sdiff_subset) hm hs
        ⟨ht.1, ht.2.trans_le hy.2⟩)
      ((hg.comp (continuous_const.prodMk continuous_id).continuousOn hmap).intervalIntegrable_of_Icc hy.1)
  have hxmap : ∀ v ∈ Icc 0 η, MapsTo (fun s : ℝ => (s, v)) (Icc 0 x) (quadrant η) :=
    fun v hv s hs => ⟨⟨hs.1, hs.2.trans hx.2⟩, hv⟩
  have hu : ∀ v ∈ Icc 0 η, IntervalIntegrable
      (fun s => partialU (quadrant η) f (s, v)) volume 0 x :=
    fun v hv => (hcu.comp (continuous_id.prodMk continuous_const).continuousOn
      (hxmap v hv)).intervalIntegrable_of_Icc hx.1
  have hfint : ∀ v ∈ Icc 0 η, (∫ s in (0 : ℝ)..x, partialU (quadrant η) f (s, v)) =
      f (x, v) - f (0, v) := by
    intro v hv
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (hxmap v hv))
      (fun s hs => (c1_slice_x hf ⟨hs.1.le, hs.2.le.trans hx.2⟩ hv).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2))) (hu v hv)
  calc
    _ = ∫ s in (0 : ℝ)..x, (partialU (quadrant η) f (s, y) -
        partialU (quadrant η) f (s, 0)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hi s ⟨(uIcc_of_le hx.1 ▸ hs).1, (uIcc_of_le hx.1 ▸ hs).2.trans hx.2⟩
    _ = _ := by rw [intervalIntegral.integral_sub (hu y hy) (hu 0 h0), hfint y hy, hfint 0 h0]; ring

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 1, L.242):
the horizontal first derivative integrates to the horizontal increment. -/
theorem c1_integral_x {η : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η)) (hη : 0 < η) {x y : ℝ}
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    (∫ t in (0 : ℝ)..x, partialU (quadrant η) f (t, y)) = f (x, y) - f (0, y) := by
  have hm : MapsTo (fun t : ℝ => (t, y)) (Icc 0 x) (quadrant η) :=
    fun t ht => ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm)
    (fun t ht => (c1_slice_x hf ⟨ht.1.le, ht.2.le.trans hx.2⟩ hy).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
    (((c1_partialU_continuous hη hf).comp
      (continuous_id.prodMk continuous_const).continuousOn hm).intervalIntegrable_of_Icc hx.1)

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 step 1, L.242):
the vertical first derivative integrates to the vertical increment. -/
theorem c1_integral_y {η : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (quadrant η)) (hη : 0 < η) {x y : ℝ}
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) :
    (∫ t in (0 : ℝ)..y, partialV (quadrant η) f (x, t)) = f (x, y) - f (x, 0) := by
  have hm : MapsTo (fun t : ℝ => (x, t)) (Icc 0 y) (quadrant η) :=
    fun t ht => ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
    (hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm)
    (fun t ht => (c1_slice_y hf hx ⟨ht.1.le, ht.2.le.trans hy.2⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2)))
    (((c1_partialV_continuous hη hf).comp
      (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc hy.1)

end CriticalCollapse.AxcGeo2
