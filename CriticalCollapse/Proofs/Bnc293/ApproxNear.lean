module

public import CriticalCollapse.Proofs.Bnc293.ApproxLapse

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Filter Topology YClass

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
equality on the short closed interval gives equality of its ambient data
jets, by restriction of the within-interval derivatives. -/
theorem bnc09RpLoc_short_jets {H ρ : ℝ} (hρ : 0 < ρ) (hρH : ρ ≤ H)
    {k j : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 H)) (hg : ContDiffOn ℝ k g (Icc 0 H))
    (he : EqOn f g (Icc 0 ρ)) (hj : j ≤ k) {x : ℝ} (hx : x ∈ Icc 0 ρ) :
    iteratedDerivWithin j f (Icc 0 H) x = iteratedDerivWithin j g (Icc 0 H) x := by
  have hs : Icc (0 : ℝ) ρ ⊆ Icc 0 H := Icc_subset_Icc_right hρH
  have hH : 0 < H := hρ.trans_le hρH
  have hsub (a : ℝ → ℝ) (ha : ContDiffOn ℝ j a (Icc 0 H)) :
      iteratedDerivWithin j a (Icc 0 ρ) x = iteratedDerivWithin j a (Icc 0 H) x := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset hs (uniqueDiffOn_Icc hρ) (uniqueDiffOn_Icc hH) ha hx]
  rw [← hsub f (hf.of_le (by exact_mod_cast hj)),
    ← hsub g (hg.of_le (by exact_mod_cast hj))]
  exact iteratedDerivWithin_congr he hx

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
where the cutoff radius and scalar equal the reference data, integrating
Raychaudhuri from the same zero vertex value gives exactly the reference
log-lapse as well. -/
theorem bnc09RpLoc_lapse_near {H ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hρH : ρ ≤ H)
    {r φ rS φS ωS : ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (Icc 0 H)) (hφ : ContDiffOn ℝ 3 φ (Icc 0 H))
    (hrS : ContDiffOn ℝ 4 rS (Icc 0 H)) (hφS : ContDiffOn ℝ 3 φS (Icc 0 H))
    (hωS : ContDiffOn ℝ 3 ωS (Icc 0 H)) (hωzero : ωS 0 = 0)
    (hSlope : ∀ x ∈ Icc 0 H, 1/4 ≤ derivWithin r (Icc 0 H) x)
    (her : EqOn r rS (Icc 0 ρ)) (heφ : EqOn φ φS (Icc 0 ρ))
    (hRayS : ∀ x ∈ Icc 0 H,
      derivWithin ωS (Icc 0 H) x*derivWithin rS (Icc 0 H) x =
      derivWithin (derivWithin rS (Icc 0 H)) (Icc 0 H) x+
        rS x*(derivWithin φS (Icc 0 H) x*derivWithin φS (Icc 0 H) x)) :
    EqOn (conePrimitive (coneRaySource H r φ)) ωS (Icc 0 ρ) := by
  have sub : Icc (0 : ℝ) ρ ⊆ Icc 0 H := Icc_subset_Icc_right hρH
  have hg := bnc09RpLoc_raySource_regular hH hr hφ hSlope
  have hw (x : ℝ) (hx : x ∈ Icc 0 ρ) :
      derivWithin ωS (Icc 0 H) x = coneRaySource H r φ x := by
    have hr1 := bnc09RpLoc_short_jets hρ hρH hr hrS her (show 1 ≤ 4 by decide) hx
    have hr2 := bnc09RpLoc_short_jets hρ hρH hr hrS her (show 2 ≤ 4 by decide) hx
    have hp1 := bnc09RpLoc_short_jets hρ hρH hφ hφS heφ (show 1 ≤ 3 by decide) hx
    simp only [iteratedDerivWithin_one] at hr1 hp1
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] at hr2
    have he := hRayS x (sub hx)
    rw [← hr1,← hr2,← her hx,← hp1] at he
    have hd : derivWithin r (Icc 0 H) x ≠ 0 := by linarith [hSlope x (sub hx)]
    simpa only [coneRaySource,div_eq_mul_inv] using (eq_div_iff hd).2 he
  have hd : ∀ x ∈ Icc 0 ρ, HasDerivWithinAt
      (fun x => ωS x-conePrimitive (coneRaySource H r φ) x) 0 (Icc 0 ρ) x := by
    intro x hx
    have hws := (hωS.differentiableOn (by norm_num) x (sub hx)).hasDerivWithinAt
    rw [hw x hx] at hws
    have hps := bnc09RpLoc_primitive_deriv hH hg.continuousOn (sub hx)
    have hh := (hws.mono sub).sub (hps.mono sub)
    rw [sub_self] at hh
    convert hh using 1
  intro x hx
  have he := (convex_Icc (0 : ℝ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun y hy => (show ‖(0 : ℝ)‖ ≤ (0 : ℝ) by norm_num))
    (show (0 : ℝ) ∈ Icc 0 ρ from ⟨le_rfl,hρ.le⟩) hx
  have hz : conePrimitive (coneRaySource H r φ) 0 = 0 := by simp [conePrimitive]
  simp only [Real.norm_eq_abs,hωzero,hz,sub_self,sub_zero,zero_mul] at he
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))).symm

end CriticalCollapse.Bnc293
