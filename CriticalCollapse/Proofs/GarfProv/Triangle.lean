module

public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.Gt18p.PastIntegration
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section

namespace CriticalCollapse.GarfProv

open Set MeasureTheory DoubleNull

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(GARFUNIQ-CLOSE L148-L167): Fubini on an arbitrary translated compact null triangle. -/
theorem triangle_swap {a b : ℝ} (hab : a ≤ b) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}) :
    (∫ u in a..b, ∫ v in u..b, f (u,v)) =
      ∫ v in a..b, ∫ u in a..v, f (u,v) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ => f (p.1+a,p.2+a))
      (CentreExt.centreTriangle 0 (b-a)) :=
    hf.comp (by fun_prop) (by intro p hp; exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2]⟩)
  have he := Gt18p.past_integral_swap (u := b-a) (v := b-a)
    (sub_nonneg.mpr hab) le_rfl hc
  have hl : (∫ x in 0..b-a, ∫ y in x..b-a, f (x+a,y+a)) =
      ∫ u in a..b, ∫ v in u..b, f (u,v) := by
    have hi (x : ℝ) : (∫ y in x..b-a, f (x+a,y+a)) = ∫ y in x+a..b, f (x+a,y) := by
      simpa only [sub_add_cancel] using
        (intervalIntegral.integral_comp_add_right (fun y => f (x+a,y)) (a := x) (b := b-a) a)
    simp_rw [hi]
    simpa only [sub_add_cancel, zero_add] using
      (intervalIntegral.integral_comp_add_right (f := fun u => ∫ v in u..b, f (u,v))
        (a := 0) (b := b-a) a)
  have hr : (∫ y in 0..b-a, ∫ x in 0..min (b-a) y, f (x+a,y+a)) =
      ∫ v in a..b, ∫ u in a..v, f (u,v) := by
    calc
      _ = ∫ y in 0..b-a, ∫ x in 0..y, f (x+a,y+a) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (sub_nonneg.mpr hab)] at hy
        dsimp only
        rw [min_eq_right hy.2]
      _ = _ := by
        have hi (y : ℝ) : (∫ x in 0..y, f (x+a,y+a)) = ∫ x in a..y+a, f (x,y+a) := by
          simpa only [zero_add] using
            (intervalIntegral.integral_comp_add_right (fun x => f (x,y+a)) (a := 0) (b := y) a)
        simp_rw [hi]
        simpa only [zero_add, sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (f := fun v => ∫ u in a..v, f (u,v))
            (a := 0) (b := b-a) a)
  exact hl.symm.trans (he.trans hr)

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(GARFUNIQ-CLOSE L148-L167): a continuous function on the compact triangle has
a continuous ambient representative for integration; no smooth extension is asserted. -/
theorem triangle_continuous_extension {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}) :
    ∃ F : C(ℝ × ℝ, ℝ), EqOn F f {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} := by
  let T : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}
  have hT : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  let F : C(T, ℝ) := ⟨fun p => f p, hf.domRestrict⟩
  obtain ⟨G, hG⟩ := F.exists_restrict_eq hT
  exact ⟨G, fun p hp => congrArg (fun H : C(T, ℝ) => H ⟨p,hp⟩) hG⟩

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(GARFUNIQ-CLOSE L148-L167): continuity of the two triangular primitives. -/
theorem triangle_primitives_continuous {a b : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}) :
    ContinuousOn (fun u => ∫ v in u..b, f (u,v)) (Icc a b) ∧
    ContinuousOn (fun v => ∫ u in a..v, f (u,v)) (Icc a b) := by
  obtain ⟨F, hF⟩ := triangle_continuous_extension hf
  have h1 : Continuous (fun u => ∫ v in u..b, F (u,v)) := by
    have hc : Continuous (fun u => ∫ v in b..u, F (u,v)) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      · fun_prop
      · exact continuous_id
    convert hc.neg using 1
    funext u
    exact intervalIntegral.integral_symm (f := fun v => F (u,v)) b u
  have h2 : Continuous (fun v => ∫ u in a..v, F (u,v)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    · fun_prop
    · exact continuous_id
  constructor
  · apply h1.continuousOn.congr
    intro u hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hu.2] at hv
    exact (hF ⟨hu.1, hv.1, hv.2⟩).symm
  · apply h2.continuousOn.congr
    intro v hv
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hv.1] at hu
    exact (hF ⟨hu.1, hu.2, hv.2⟩).symm

end CriticalCollapse.GarfProv
