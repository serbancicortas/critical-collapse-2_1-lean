module

public import CriticalCollapse.Proofs.FlaCm3.Local
public import CriticalCollapse.Proofs.Flat.AB2Holder

/-!
# FL-AB: the actual cone restriction and vertex-inclusive inversion

Source:.
The Abel integral carrier is landed; the cone carrier below also retains the
value at the vertex, where a zero-length Abel integral alone is zero.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral CriticalCollapse.Abel YClass

/--: the flat centre average restricted to the outgoing
cone from u0. Coordinates obey t=(u+v)/2 and rho=(v-u)/2 (L.1015). -/
noncomputable def flatCone (u₀ : ℝ) (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  flatA F ((u₀ + v) / 2) ((v - u₀) / 2)

/-- Graph node FL-AB: on the positive cone,
the restriction of the arcsine average is precisely the landed Abel transform. -/
theorem flAb_cone_eq (F : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    flatCone 0 F v = flatAbel F v := by
  let g : ℝ → ℝ := fun τ => F τ * (τ * (v - τ)) ^ (-(1 / 2 : ℝ))
  have hc : v / 2 ≠ 0 := by positivity
  have hs := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) g hc (v / 2)
  have hl : v / 2 * (-1) + v / 2 = 0 := by ring
  have hr : v / 2 * 1 + v / 2 = v := by ring
  rw [hl, hr] at hs
  have hweight (s : ℝ) (hsm : s ∈ uIcc (-1 : ℝ) 1) :
      (v / 2) * g (v / 2 * s + v / 2) =
        F (v / 2 + v / 2 * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hsm
    have hn : 0 ≤ 1 - s ^ 2 := by nlinarith [hsm.1, hsm.2]
    have hp : (v / 2 * s + v / 2) * (v - (v / 2 * s + v / 2)) =
        (v / 2) ^ 2 * (1 - s ^ 2) := by ring
    have he : ((v / 2) ^ 2) ^ (-(1 / 2 : ℝ)) = (v / 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ v / 2)]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp
    dsimp [g]
    rw [hp, Real.mul_rpow (sq_nonneg _) hn, he]
    rw [show v / 2 * s + v / 2 = v / 2 + v / 2 * s by ring]
    field_simp
  have hi : (v / 2) * ∫ s in (-1 : ℝ)..1, g (v / 2 * s + v / 2) =
      ∫ s in (-1 : ℝ)..1,
        F (v / 2 + v / 2 * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr hweight
  rw [hs, smul_eq_mul] at hi
  have hcancel : v / 2 * (v / 2)⁻¹ = 1 := mul_inv_cancel₀ hc
  rw [← mul_assoc, hcancel, one_mul] at hi
  simpa only [flatCone, flatA, flatAbel, zero_add, sub_zero, g] using
    congrArg (fun z : ℝ => (1 / π) * z) hi.symm

/-- Graph node FL-AB: the actual cone map
retains its centre value at the vertex. -/
theorem flAb_cone_vertex (F : ℝ → ℝ) (u₀ : ℝ) : flatCone u₀ F u₀ = F u₀ := by
  simpa [flatCone, show (u₀ + u₀) / 2 = u₀ by ring] using flA_gamma F u₀

/-- Graph node FL-AB: the inverse is the
vertex-friendly formula (star), and its cone values agree with f including zero. -/
theorem flAb_inversion {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) :
    (∀ τ, abelInverse ℓ f τ = f 0 + τ * ∫ x in (0 : ℝ)..1,
      derivWithin f (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) ∧
    ContinuousOn (abelInverse ℓ f) (Icc 0 ℓ) ∧
    EqOn (flatCone 0 (abelInverse ℓ f)) f (Icc 0 ℓ) ∧
    (∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 ℓ) →
      EqOn (flatCone 0 G) f (Icc 0 ℓ) → EqOn G (abelInverse ℓ f) (Icc 0 ℓ)) := by
  refine ⟨fun _ => rfl, continuousOn_abelInverse hℓ hf, ?_, ?_⟩
  · intro v hv
    rcases hv.1.eq_or_lt with h | h
    · subst v
      simp [flAb_cone_vertex, abelInverse]
    · rw [flAb_cone_eq _ h, flatAbel_abelInverse hℓ hf ⟨h, hv.2⟩]
  · intro G hG hGf
    exact (gtCtAb0_abelInversion hℓ hf).2.2.2 G hG (fun v hv => by
      rw [← flAb_cone_eq G hv.1]
      exact hGf ⟨hv.1.le, hv.2⟩)

/-- Graph node FL-AB (GT-CT-AB2): the Holder
clause on the source's local intervals 0<ell<=1, with the vertex included. -/
theorem flAb_holder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemC2Holder α ℓ f) :
    MemC2Holder (α - 1 / 2) ℓ (abelInverse ℓ f) := by
  have hY := (gtCtY1_c2alpha_subset hf).1
  refine ⟨(gtCtAb2 hα hℓ hℓ1 hY).1,
    ⟨gtCtAb2CM α * ySemi α ℓ f, ?_⟩⟩
  rintro r ⟨x, hx, y, hy, hne, rfl⟩
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _)]
  exact (gtCtAb2_holderBound hα hℓ hℓ1 hY).1 x hx y hy

end CriticalCollapse.Flat
