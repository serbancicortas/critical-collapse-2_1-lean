module

public import CriticalCollapse.Proofs.FlAb.Main
public import CriticalCollapse.Model.DomainOfDependence

/-!
# GT-13(a,b): centre representation, inversion, and injectivity of centre data

Source:; FL-AB with.
The cone integral is used only for positive cone parameter. At the vertex the
actual centre average has value F(0), whereas the zero-length integral is zero.
-/

@[expose] public section

namespace CriticalCollapse.Gt13

open Real Set MeasureTheory intervalIntegral
open CriticalCollapse.Flat CriticalCollapse.Abel

/--: the centre representation in null coordinates,
using the landed arcsine average and t=(u+v)/2, rho=(v-u)/2. -/
noncomputable def centreField (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  flatA F ((p.1 + p.2) / 2) ((p.2 - p.1) / 2)

/-- Graph node GT-13(a): the arcsine
representation is C2, solves the radial wave equation off the centre, and has
centre value F and vanishing radial derivative. -/
theorem gt13_centreRepresentation {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => flatA F p.1 p.2) ∧
    ContDiff ℝ 2 (centreField F) ∧
    (∀ t, centreField F (t, t) = F t) ∧
    (∀ t, HasDerivAt (fun ρ => flatA F t ρ) 0 0) ∧
    (∀ t ρ, 0 < ρ →
      deriv (fun r => deriv (fun r' => flatA F t r') r) ρ +
        ρ⁻¹ * deriv (fun r => flatA F t r) ρ -
        deriv (fun s => deriv (fun s' => flatA F s' ρ) s) t = 0) := by
  refine ⟨flA_C2 hF, ?_, ?_, flA_drho_gamma hF, flA_L0 hF⟩
  · exact (flA_C2 hF).comp
      (((contDiff_fst.add contDiff_snd).div_const 2).prodMk
        ((contDiff_snd.sub contDiff_fst).div_const 2))
  · intro t
    simp only [centreField, sub_self, zero_div, show (t + t) / 2 = t by ring]
    exact flA_gamma F t

/-- Graph node GT-13(b): the cone restriction
is the stated Abel integral, with the actual value F(0) at the vertex. -/
theorem gt13_coneValues (F : ℝ → ℝ) :
    centreField F (0, 0) = F 0 ∧
    ∀ v, 0 < v → centreField F (0, v) =
      (1 / π) * ∫ τ in (0 : ℝ)..v,
        F τ * (τ * (v - τ)) ^ (-(1 / 2 : ℝ)) := by
  exact ⟨flAb_cone_vertex F 0, fun _ hv => flAb_cone_eq F hv⟩

/-- Graph node GT-13(b):
C1 cone data have the stated Abel inverse, including the vertex; this inverse
is the unique continuous centre datum inducing those cone values. -/
theorem gt13_abelInversion {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) :
    ContinuousOn (abelInverse ℓ f) (Icc 0 ℓ) ∧
    (∀ τ ∈ Icc 0 ℓ, abelInverse ℓ f τ = f 0 + Real.sqrt τ *
      ∫ σ in (0 : ℝ)..τ,
        derivWithin f (Icc 0 ℓ) σ * (τ - σ) ^ (-(1 / 2 : ℝ))) ∧
    (∀ τ, abelInverse ℓ f τ = f 0 + τ * ∫ x in (0 : ℝ)..1,
      derivWithin f (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) ∧
    EqOn (fun v => centreField (abelInverse ℓ f) (0, v)) f (Icc 0 ℓ) ∧
    (∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 ℓ) →
      EqOn (fun v => centreField G (0, v)) f (Icc 0 ℓ) →
      EqOn G (abelInverse ℓ f) (Icc 0 ℓ)) := by
  obtain ⟨hstar, hc, hi, hu⟩ := flAb_inversion hℓ hf
  refine ⟨hc, ?_, hstar, hi, hu⟩
  intro τ hτ
  simpa only [Real.sqrt_eq_rpow, abelI] using (abelInverse_eq (f := f) hτ)

/-- Graph node GT-13(b,c): the cone values
uniquely determine continuous flat centre data, including both endpoints. -/
theorem gt13_centreData_unique {ℓ : ℝ} (hℓ : 0 < ℓ) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 ℓ)) (hG : ContinuousOn G (Icc 0 ℓ))
    (hcone : ∀ v ∈ Ioc 0 ℓ, centreField F (0, v) = centreField G (0, v)) :
    EqOn F G (Icc 0 ℓ) := by
  apply gtCtAb0_flatAbel_injective hℓ hF hG
  intro v hv
  rw [← flAb_cone_eq F hv.1, ← flAb_cone_eq G hv.1]
  exact hcone v hv

/-- Graph node GT-13(a,c): the
centre average on an interval depends only on centre data in that interval. -/
theorem gt13_centreField_congr {ℓ : ℝ} {F G : ℝ → ℝ}
    (h : EqOn F G (Icc 0 ℓ)) :
    EqOn (centreField F) (centreField G) (domainOfDependence (ℓ / 2)) := by
  intro p hp
  change 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * (ℓ / 2) at hp
  unfold centreField flatA
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  dsimp only
  rw [h (show (p.1 + p.2) / 2 + (p.2 - p.1) / 2 * s ∈ Icc 0 ℓ from
    ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2.1) (show 0 ≤ s + 1 by linarith [hs.1])],
     by nlinarith [mul_nonneg (sub_nonneg.mpr hp.2.1) (show 0 ≤ 1 - s by linarith [hs.2])]⟩)]

/-- Graph node GT-13(c), represented-solution subcase: two centre representations with the same cone trace coincide
throughout the closed model triangle. -/
theorem gt13_represented_unique {ℓ : ℝ} (hℓ : 0 < ℓ) {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 ℓ)) (hG : ContinuousOn G (Icc 0 ℓ))
    (hcone : ∀ v ∈ Ioc 0 ℓ, centreField F (0, v) = centreField G (0, v)) :
    EqOn (centreField F) (centreField G) (domainOfDependence (ℓ / 2)) :=
  gt13_centreField_congr (gt13_centreData_unique hℓ hF hG hcone)

/-- Graph node GT-13(b):
for the cone trace of C2 centre data, inversion recovers the original F.
Regularity of the cone trace is derived, rather than assumed. -/
theorem gt13_recover_centreData {ℓ : ℝ} (hℓ : 0 < ℓ) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) :
    let f := fun v => centreField F (0, v)
    EqOn F (abelInverse ℓ f) (Icc 0 ℓ) ∧
    (∀ τ ∈ Icc 0 ℓ, F τ = f 0 + Real.sqrt τ *
      ∫ σ in (0 : ℝ)..τ, deriv f σ * (τ - σ) ^ (-(1 / 2 : ℝ))) ∧
    (∀ τ ∈ Icc 0 ℓ, F τ = f 0 + τ * ∫ x in (0 : ℝ)..1,
      deriv f (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
  let f := fun v => centreField F (0, v)
  have hf : ContDiff ℝ 1 f :=
    ((gt13_centreRepresentation hF).2.1.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hinv := gt13_abelInversion hℓ hf.contDiffOn
  have heq : EqOn F (abelInverse ℓ f) (Icc 0 ℓ) :=
    hinv.2.2.2.2 F hF.continuous.continuousOn (fun _ _ => rfl)
  have hder : ∀ σ ∈ Icc 0 ℓ, derivWithin f (Icc 0 ℓ) σ = deriv f σ := by
    intro σ hσ
    exact (hf.differentiable (by norm_num) σ).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hℓ σ hσ)
  refine ⟨heq, ?_, ?_⟩
  · intro τ hτ
    rw [heq hτ, hinv.2.1 τ hτ]
    congr 2
    apply intervalIntegral.integral_congr
    intro σ hσ
    dsimp only
    rw [uIcc_of_le hτ.1] at hσ
    rw [hder σ ⟨hσ.1, hσ.2.trans hτ.2⟩]
  · intro τ hτ
    rw [heq hτ, hinv.2.2.1 τ]
    congr 2
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [uIcc_of_le zero_le_one] at hx
    rw [hder (τ * x) ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.2]⟩]

end CriticalCollapse.Gt13
