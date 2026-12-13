module

public import CriticalCollapse.Proofs.MgEndB.GlobalGeometry

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology Mg155 Cont180

/-- MG-MODEL-BOUNDS (MASS-GAP L739): the source coefficient uB' is
the actual within-derivative on the full closed model time interval, at
every point of the development, including the top vertex when present. -/
theorem model_bondi_time_derivative_global {k : ℕ} {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R d D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    derivWithin (uB D r) (Icc 0 (2 * R)) p.1 = bondiC D r p := by
  have hdom := hd.2.1 hp
  have ht : p.1 ∈ Icc 0 (2 * R) := ⟨hdom.1,hdom.2.1.trans hdom.2.2⟩
  have hdiag : (p.1,p.1) ∈ D :=
    hd.2.2.2.1 p hp _ ⟨ht.1,le_rfl,ht.2⟩ le_rfl hdom.2.1
  obtain ⟨b,hb,hbR,hpb,hbD,hcase⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 2 * R ∧ p.1 ≤ b ∧
      (b,b) ∈ D ∧ (p.1 < b ∨ b = 2 * R) := by
    by_cases he : p.1 = 2 * R
    · exact ⟨2*R,by linarith only [hd.1],le_rfl,he.le,he ▸ hdiag,Or.inr rfl⟩
    · have hlt : p.1 < 2*R := lt_of_le_of_ne ht.2 he
      obtain ⟨O,hO,hDO⟩ := hd.2.2.1
      let V : Set ℝ := (fun t : ℝ => (t,t)) ⁻¹' O
      have hV : IsOpen V := hO.preimage (continuous_id.prodMk continuous_id)
      have hpV : p.1 ∈ V := by
        change (p.1,p.1) ∈ O
        rw [hDO] at hdiag
        exact hdiag.1
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV p.1 hpV
      let b := p.1 + min ε (2*R-p.1) / 2
      have hmin : 0 < min ε (2*R-p.1) := lt_min hε (sub_pos.mpr hlt)
      have hpb : p.1 < b := by dsimp only [b]; linarith only [hmin]
      have hbR : b ≤ 2*R := by dsimp only [b]; linarith only [min_le_right ε (2*R-p.1),hlt]
      have hbV : b ∈ V := hball (by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hpb)]
        dsimp only [b]
        linarith only [min_le_left ε (2*R-p.1),hmin])
      have hbD : (b,b) ∈ D := by
        rw [hDO]
        exact ⟨hbV,⟨ht.1.trans hpb.le,le_rfl,hbR⟩⟩
      exact ⟨b,lt_of_le_of_lt ht.1 hpb,hbR,hpb.le,hbD,Or.inl hpb⟩
  have hmap : MapsTo (fun t : ℝ => (t,t)) (Icc 0 b) D := fun t ht' =>
    hd.2.2.2.1 (b,b) hbD (t,t) ⟨ht'.1,le_rfl,ht'.2.trans hbR⟩ ht'.2 ht'.2
  have hsol := hd.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1
    norm_cast at hk ⊢
    omega)
  have hc : ContinuousOn (fun t => 2 * partialV D r (t,t)) (Icc 0 b) :=
    ((DoubleNull.contDiffOn_partialV (n := 1) hr2 hsol.2.1).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_id) hmap).const_mul 2
  have hm : p.1 ∈ Icc 0 b := ⟨ht.1,hpb⟩
  have hi : IntervalIntegrable (fun t => 2 * partialV D r (t,t)) MeasureTheory.volume 0 p.1 :=
    (hc.mono (Icc_subset_Icc_right hpb)).intervalIntegrable_of_Icc ht.1
  have : Fact (p.1 ∈ Icc 0 b) := ⟨hm⟩
  have hder := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := p.1)
    (s := Icc 0 b) (t := Icc 0 b) hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p.1) (hc p.1 hm)
  have hder' : HasDerivWithinAt (uB D r) (2 * partialV D r (p.1,p.1)) (Icc 0 (2*R)) p.1 := by
    rcases hcase with hlt | rfl
    · exact hder.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio b,isOpen_Iio,hlt,fun x hx => ⟨hx.2.1,hx.1.le⟩⟩)
    · exact hder
  exact hder'.derivWithin ((uniqueDiffOn_Icc (by linarith only [hd.1] : (0:ℝ)<2*R)) p.1 ht)

end CriticalCollapse.MgEndB
