module

public import CriticalCollapse.Proofs.Bnc293.RaySource
public import CriticalCollapse.Proofs.Bnc293.Primitive

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology YClass

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
integrating the approximating Raychaudhuri sources from zero gives C³
normalized logarithmic lapses converging in C³ to the actual cone lapse.
The source radius/scalar convergence is in C⁴/C³, and the strict reference
slope margin is supplied by the separately proved width calculation. -/
theorem bnc09RpLoc_lapse_tendsto {H : ℝ} (hH : 0 < H)
    {r φ : ℕ → ℝ → ℝ} {r₀ φ₀ ω₀ : ℝ → ℝ}
    (hr : ∀ n, ContDiffOn ℝ 4 (r n) (Icc 0 H))
    (hφ : ∀ n, ContDiffOn ℝ 3 (φ n) (Icc 0 H))
    (hr₀ : ContDiffOn ℝ 4 r₀ (Icc 0 H)) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Icc 0 H))
    (hω₀ : ContDiffOn ℝ 3 ω₀ (Icc 0 H)) (hωzero : ω₀ 0 = 0)
    (hSlope : ∀ x ∈ Icc 0 H, 3/8 ≤ derivWithin r₀ (Icc 0 H) x)
    (hRay : ∀ x ∈ Icc 0 H,
      derivWithin ω₀ (Icc 0 H) x*derivWithin r₀ (Icc 0 H) x =
      derivWithin (derivWithin r₀ (Icc 0 H)) (Icc 0 H) x+
        r₀ x*(derivWithin φ₀ (Icc 0 H) x*derivWithin φ₀ (Icc 0 H) x))
    (hre : Tendsto (fun n => ckNorm 4 H (r n-r₀)) atTop (𝓝 0))
    (hφe : Tendsto (fun n => ckNorm 3 H (φ n-φ₀)) atTop (𝓝 0)) :
    (∀ n, conePrimitive (coneRaySource H (r n) (φ n)) 0 = 0) ∧
    (∀ᶠ n in atTop,
      ContDiffOn ℝ 3 (conePrimitive (coneRaySource H (r n) (φ n))) (Icc 0 H) ∧
      (∀ x ∈ Icc 0 H, 1/4 ≤ derivWithin (r n) (Icc 0 H) x) ∧
      (∀ x ∈ Icc 0 H,
        derivWithin (conePrimitive (coneRaySource H (r n) (φ n))) (Icc 0 H) x*
          derivWithin (r n) (Icc 0 H) x =
        derivWithin (derivWithin (r n) (Icc 0 H)) (Icc 0 H) x+
          r n x*(derivWithin (φ n) (Icc 0 H) x*derivWithin (φ n) (Icc 0 H) x))) ∧
    Tendsto (fun n => ckNorm 3 H (conePrimitive (coneRaySource H (r n) (φ n))-ω₀))
      atTop (𝓝 0) := by
  have hI := uniqueDiffOn_Icc hH
  obtain ⟨hlow,hsource⟩ := bnc09RpLoc_raySource_tendsto hH hr hφ hr₀ hφ₀ hSlope hre hφe
  have hl₀ : ∀ x ∈ Icc 0 H, 1/4 ≤ derivWithin r₀ (Icc 0 H) x := by
    intro x hx
    linarith [hSlope x hx]
  have hg₀ := bnc09RpLoc_raySource_regular hH hr₀ hφ₀ hl₀
  have hgs : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (coneRaySource H (r n) (φ n)) (Icc 0 H) := by
    filter_upwards [hlow] with n hn
    exact bnc09RpLoc_raySource_regular hH (hr n) (hφ n) hn
  have hwderiv (x : ℝ) (hx : x ∈ Icc 0 H) :
      derivWithin ω₀ (Icc 0 H) x = coneRaySource H r₀ φ₀ x := by
    have hd : derivWithin r₀ (Icc 0 H) x ≠ 0 := by linarith [hl₀ x hx]
    simpa only [coneRaySource,div_eq_mul_inv] using (eq_div_iff hd).2 (hRay x hx)
  have hwEq : EqOn ω₀ (conePrimitive (coneRaySource H r₀ φ₀)) (Icc 0 H) := by
    have hd : ∀ x ∈ Icc 0 H, HasDerivWithinAt
        (fun x => ω₀ x-conePrimitive (coneRaySource H r₀ φ₀) x) 0 (Icc 0 H) x := by
      intro x hx
      have hw := (hω₀.differentiableOn (by norm_num) x hx).hasDerivWithinAt
      rw [hwderiv x hx] at hw
      have hh := hw.sub (bnc09RpLoc_primitive_deriv hH hg₀.continuousOn hx)
      rw [sub_self] at hh
      convert hh using 1
    intro x hx
    have he := (convex_Icc (0 : ℝ) H).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun y hy => (show ‖(0 : ℝ)‖ ≤ (0 : ℝ) by norm_num))
      (show (0 : ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩) hx
    have hz : conePrimitive (coneRaySource H r₀ φ₀) 0 = 0 := by simp [conePrimitive]
    simp only [Real.norm_eq_abs,hωzero,hz,sub_self,sub_zero,zero_mul] at he
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))
  refine ⟨fun n => by simp [conePrimitive],?_,?_⟩
  · filter_upwards [hlow,hgs] with n hn hgn
    refine ⟨bnc09RpLoc_primitive_regular hH hgn,hn,?_⟩
    intro x hx
    have hd : derivWithin (r n) (Icc 0 H) x ≠ 0 := by linarith [hn x hx]
    rw [(bnc09RpLoc_primitive_deriv hH hgn.continuousOn hx).derivWithin (hI x hx)]
    simp only [coneRaySource,mul_assoc,inv_mul_cancel₀ hd,mul_one]
  · have hi := bnc09RpLoc_primitive_tendsto hH hgs hg₀ hsource
    have he (n : ℕ) : ckNorm 3 H (conePrimitive (coneRaySource H (r n) (φ n))-ω₀) =
        ckNorm 3 H (conePrimitive (coneRaySource H (r n) (φ n))-
          conePrimitive (coneRaySource H r₀ φ₀)) := by
      apply bnc09RpLoc_ckNorm_congr
      intro x hx
      simp only [Pi.sub_apply,hwEq hx]
    simpa only [he] using hi

end CriticalCollapse.Bnc293
