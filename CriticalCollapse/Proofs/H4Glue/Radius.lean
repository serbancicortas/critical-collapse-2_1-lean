module

public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.Upg277.InteriorSmoothInverse

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-AREA#radius-diffeo (H4-CHECK L266–269): a C4 radius
with the source positive lower slope has a C4 inverse, including both
endpoints. The image is the actual closed area interval. -/
theorem h4Area_radiusDiffeo {a b c : ℝ} {r : ℝ → ℝ}
    (hab : a < b) (hc : 0 < c) (hr : ContDiffOn ℝ 4 r (Icc a b))
    (hpos : ∀ x ∈ Icc a b, c ≤ derivWithin r (Icc a b) x) :
    ContDiffOn ℝ 4 r (Icc a b) ∧
    (∀ x ∈ Icc a b, c ≤ derivWithin r (Icc a b) x) ∧
    StrictMonoOn r (Icc a b) ∧
    r '' Icc a b = Icc (r a) (r b) ∧
    ContDiffOn ℝ 4 (Function.invFunOn r (Icc a b)) (Icc (r a) (r b)) ∧
    LeftInvOn (Function.invFunOn r (Icc a b)) r (Icc a b) ∧
    RightInvOn (Function.invFunOn r (Icc a b)) r (Icc (r a) (r b)) := by
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    (m := 4) ordConnected_Icc (⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩) hr (by norm_num)
    (fun x hx => hc.trans_le (hpos x hx))
  have him := hr.continuousOn.image_Icc_of_monotoneOn hab.le hd.strictMonoOn.monotoneOn
  refine ⟨hr,hpos,hd.strictMonoOn,him,?_,hd.leftInvOn,?_⟩
  · simpa only [him, Nat.cast_ofNat] using hd.contDiffOn_inv
  · simpa only [him] using hd.rightInvOn

/-- Graph node H4-AREA#interior-smooth (H4-CHECK L44–49, L271),
area-coordinate analytic step: smooth radius and scalar on the interior
half-open interval give smooth data, including the centre. The full
radius inverse is used, so its restriction agrees with the outer chart. -/
theorem h4Area_interiorSmooth_of_inputs {a b : ℝ} {r φ : ℝ → ℝ}
    (ha : a < 0) (hb : 0 ≤ b)
    (hr : ContDiffOn ℝ 1 r (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x)
    (hRIISM_radius : ContDiffOn ℝ (⊤ : ℕ∞) r (Ico a 0))
    (hRIISM_scalar : ContDiffOn ℝ (⊤ : ℕ∞) φ (Ico a 0)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (φ ∘ Function.invFunOn r (Icc a b))
      (Ico (r a) (r 0)) := by
  exact Upg277.h4Area_smooth_comp_inverse ha hb hr hpos hRIISM_radius hRIISM_scalar

end CriticalCollapse.H4Glue
