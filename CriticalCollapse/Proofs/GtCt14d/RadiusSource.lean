module

public import CriticalCollapse.Proofs.GtCt14d.RadiusLower

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b S0R SmallSet2.Unique

/-- Graph node GT-CT-14 (proof L.355): first partial of the radius source. -/
theorem pd_radiusSource {Λ : ℝ} {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {X : Triple}
    (hr : ContDiffOn ℝ 2 X.1 D) (hw : ContDiffOn ℝ 2 X.2.1 D)
    (d : Bool) {p : ℝ × ℝ} (hp : p ∈ D) :
    pd D d (radiusSource Λ X) p = 2 * |Λ| * Real.exp (X.2.1 p) *
      (pd D d X.1 p + X.1 p * pd D d X.2.1 p) := by
  have dr := hr.differentiableOn two_ne_zero
  have dw := hw.differentiableOn two_ne_zero
  have e : EqOn (radiusSource Λ X) (fun q => 2 * |Λ| * (Real.exp (X.2.1 q) * X.1 q)) D :=
    fun _ _ => by dsimp [radiusSource]; ring
  simp only [pd_congr d e hp, pd_const_mul hu (f := fun q => Real.exp (X.2.1 q) * X.1 q) (dw.exp.mul dr) (2 * |Λ|) d hp,
    pd_mul hu dw.exp dr d hp, pd_exp hu dw d hp]
  ring

/-- Graph node GT-CT-14 (proof L.355): second partial of the radius source. -/
theorem pd2_radiusSource {Λ : ℝ} {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {X : Triple}
    (hr : ContDiffOn ℝ 2 X.1 D) (hw : ContDiffOn ℝ 2 X.2.1 D)
    (d₁ d₂ : Bool) {p : ℝ × ℝ} (hp : p ∈ D) :
    pd D d₁ (pd D d₂ (radiusSource Λ X)) p = 2 * |Λ| * Real.exp (X.2.1 p) *
      (pd D d₁ (pd D d₂ X.1) p + pd D d₁ X.1 p * pd D d₂ X.2.1 p +
        pd D d₂ X.1 p * pd D d₁ X.2.1 p + X.1 p *
          (pd D d₁ (pd D d₂ X.2.1) p + pd D d₁ X.2.1 p * pd D d₂ X.2.1 p)) := by
  have dr := hr.differentiableOn two_ne_zero
  have dw := hw.differentiableOn two_ne_zero
  have dr' := (pd_contDiffOn hu hr d₂).differentiableOn one_ne_zero
  have dw' := (pd_contDiffOn hu hw d₂).differentiableOn one_ne_zero
  have e : EqOn (pd D d₂ (radiusSource Λ X))
      (fun q => 2 * |Λ| * (Real.exp (X.2.1 q) *
        (pd D d₂ X.1 q + X.1 q * pd D d₂ X.2.1 q))) D := fun q hq => by
    rw [pd_radiusSource hu hr hw d₂ hq]; ring
  simp only [pd_congr d₁ e hp, pd_const_mul hu (f := fun q => Real.exp (X.2.1 q) * (pd D d₂ X.1 q + X.1 q * pd D d₂ X.2.1 q)) (dw.exp.mul (dr'.add (dr.mul dw')))
    (2 * |Λ|) d₁ hp, pd_mul hu (g := fun q => pd D d₂ X.1 q + X.1 q * pd D d₂ X.2.1 q) dw.exp (dr'.add (dr.mul dw')) d₁ hp,
    pd_exp hu dw d₁ hp, pd_add hu (g := fun q => X.1 q * pd D d₂ X.2.1 q) dr' (dr.mul dw') d₁ hp, pd_mul hu dr dw' d₁ hp]
  ring

end CriticalCollapse.GtCt14
