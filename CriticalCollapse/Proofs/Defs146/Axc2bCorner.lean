module

public import CriticalCollapse.Proofs.Defs146.Axc2bEdge
public import CriticalCollapse.Proofs.AxcEU.PrimitiveDerivative

@[expose] public section

namespace CriticalCollapse.Defs146

open Set MeasureTheory

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–796): a bounded
punctured field multiplied by a continuous vanishing corner weight obeys
its integrated transport all the way from the corner. This is the endpoint
step for the weighted actual jets; no unweighted corner limit is needed. -/
theorem gtCtAxc2b_weighted_corner_transport {η B : ℝ} (hη : 0 < η)
    {w F G : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 η)) (hw0 : w 0=0)
    (hF : ContinuousOn F (Ioc 0 η)) (hB : ∀ t ∈ Ioc 0 η, ‖F t‖ ≤ B)
    (hG : IntervalIntegrable G volume 0 η)
    (hd : ∀ t ∈ Ioo 0 η, HasDerivAt (fun x => w x*F x) (G t) t) :
    ∀ y ∈ Icc 0 η, w y*F y = ∫ t in (0:ℝ)..y, G t := by
  have hwc : Continuous (fun t : Icc (0:ℝ) η => w t) :=
    hw.comp_continuous continuous_subtype_val (fun t => t.property)
  have hbc : ∀ t : Icc (0:ℝ) η, ‖F t‖ ≤ max B ‖F 0‖ := by
    intro t
    by_cases hz : t.val=0
    · simpa only [hz] using le_max_right B ‖F 0‖
    · exact (hB t ⟨lt_of_le_of_ne t.property.1 (Ne.symm hz),t.property.2⟩).trans (le_max_left _ _)
  have hmap : MapsTo (fun t : Icc (0:ℝ) η => (t:ℝ))
      {t : Icc (0:ℝ) η | w t ≠ 0} (Ioc 0 η) := by
    intro t ht
    refine ⟨?_,t.property.2⟩
    have hne : t.val ≠ 0 := by intro hz; exact ht (by simpa only [hz] using hw0)
    exact lt_of_le_of_ne t.property.1 (Ne.symm hne)
  have hfc := hF.comp continuous_subtype_val.continuousOn hmap
  have hc : ContinuousOn (fun t => w t*F t) (Icc 0 η) :=
    continuousOn_iff_continuous_domRestrict.mpr (gtCtAxc2b_weighted_profile_continuous hwc hbc hfc)
  intro y hy
  have hm : Icc (0:ℝ) y ⊆ Icc 0 η := fun t ht => ⟨ht.1,ht.2.trans hy.2⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 (hc.mono hm)
    (fun t ht => hd t ⟨ht.1,ht.2.trans_le hy.2⟩)
    (hG.mono_set (by simpa only [uIcc_of_le hy.1,uIcc_of_le hη.le] using hm))
  simpa only [hw0,zero_mul,sub_zero] using hi.symm

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806):
a literal weighted integral row gives its transport derivative wherever
the RHS is continuous within the characteristic interval. Integrability
allows the singular initial corner and the endpoint derivative is one-sided. -/
theorem gtCtAxc2b_transport_of_integral {η y c : ℝ} (hη : 0 ≤ η)
    (hy : y ∈ Icc 0 η) {w F G : ℝ → ℝ}
    (hi : IntervalIntegrable G volume 0 η)
    (hc : ContinuousWithinAt G (Icc 0 η) y)
    (heq : ∀ t ∈ Icc 0 η, w t*F t = c+∫ s in (0:ℝ)..t, G s) :
    HasDerivWithinAt (fun t => w t*F t) (G y) (Icc 0 η) y := by
  have hd := (AxcEU.primitive_hasDerivWithinAt hη hy hi hc).const_add c
  exact hd.congr (fun t ht => heq t ht) (heq y hy)

end CriticalCollapse.Defs146
