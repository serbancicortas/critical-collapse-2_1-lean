module

public import CriticalCollapse.Proofs.Mgp282.Carriers

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180 BondiS210

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
  (hSU0 : UniqueDiffOn ℝ (P \ centerLine)) (hP : P ⊆ D)
  (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
  (hv : ∀ q ∈ P, 0 < partialV D r q)
include hΛ h hSU0 hP hpast hv

/-- Graph node MG-PSI-REG#stepB (MASS-GAP L590): (B1) on the general
positive past set, obtained directly from the frozen wave equation. -/
lemma bondi_wave : ∀ q ∈ bondiImage D r (P \ centerLine), 0 < q.2 →
    2 * partialU (bondiImage D r (P \ centerLine)) (bondiX D r φ (P \ centerLine)) q + q.2⁻¹ * bondiW D r φ (P \ centerLine) q -
      q.2⁻¹ * partialV (bondiImage D r (P \ centerLine))
        (fun s => s.2 * bondiGamBar D r (P \ centerLine) s * bondiX D r φ (P \ centerLine) s) q = 0 := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hP hpast hv
  rintro _ ⟨p, hp, rfl⟩ hq
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2] at hq ⊢
  have hρ : r p ≠ 0 := hq.ne'
  have hpi := pastSet_subset_closure_interior (hP.trans h.2.1) hpast hSU0 hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  have hmem := mem_image_of_mem (chartMap (uB D r) r) hp
  have dX0 := dn_dX0 hs hp hA
  have dgb : DifferentiableWithinAt ℝ
      (fun q => -2 * partialU ((P \ centerLine)) r q / bondiC D r q) ((P \ centerLine)) p :=
    dwa_div ((dn_dB hs hp).const_mul (-2)) (hcv p hp).1 hc.2.ne'
  have d1 : DifferentiableWithinAt ℝ (fun q => r q *
      (-2 * partialU ((P \ centerLine)) r q / bondiC D r q)) ((P \ centerLine)) p := (dn_dr hs hp).mul dgb
  have dG1 : DifferentiableWithinAt ℝ (fun q => r q *
      (-2 * partialU ((P \ centerLine)) r q / bondiC D r q) *
      (partialV ((P \ centerLine)) φ q / partialV ((P \ centerLine)) r q)) ((P \ centerLine)) p := d1.mul dX0
  have hXeq := eqOn_pullback (G := fun q => partialV ((P \ centerLine)) φ q / partialV ((P \ centerLine)) r q)
    hinj (fun p' hp' => val_X hΛ h hSU0 hP hpast hv hp')
  have hUX : partialU (bondiImage D r (P \ centerLine)) (bondiX D r φ (P \ centerLine)) (chartMap (uB D r) r p) =
      (partialU ((P \ centerLine)) (fun q => partialV ((P \ centerLine)) φ q / partialV ((P \ centerLine)) r q) p -
        partialU ((P \ centerLine)) r p / partialV ((P \ centerLine)) r p *
          partialV ((P \ centerLine)) (fun q => partialV ((P \ centerLine)) φ q / partialV ((P \ centerLine)) r q) p) /
        bondiC D r p := by
    rw [Calc.partialU_congr (s := bondiImage D r (P \ centerLine)) hXeq hmem]
    exact (pull_at hΛ h hSU0 hP hpast hv hp dX0).2
  have hF3 := eqOn_pullback (F := fun s : ℝ × ℝ => s.2 * bondiGamBar D r (P \ centerLine) s * bondiX D r φ (P \ centerLine) s)
    (G := fun q => r q * (-2 * partialU ((P \ centerLine)) r q / bondiC D r q) *
      (partialV ((P \ centerLine)) φ q / partialV ((P \ centerLine)) r q)) hinj (fun p' hp' => by
    have h2' : (chartMap (uB D r) r p').2 = r p' := rfl
    show (chartMap (uB D r) r p').2 * bondiGamBar D r (P \ centerLine) (chartMap (uB D r) r p') *
      bondiX D r φ (P \ centerLine) (chartMap (uB D r) r p') = r p' *
        (-2 * partialU ((P \ centerLine)) r p' / bondiC D r p') *
        (partialV ((P \ centerLine)) φ p' / partialV ((P \ centerLine)) r p')
    rw [h2', val_gb hΛ h hSU0 hP hpast hv hp', val_X hΛ h hSU0 hP hpast hv hp'])
  have hV3 : partialV (bondiImage D r (P \ centerLine))
      (fun s => s.2 * bondiGamBar D r (P \ centerLine) s * bondiX D r φ (P \ centerLine) s) (chartMap (uB D r) r p) =
      partialV ((P \ centerLine)) (fun q => r q * (-2 * partialU ((P \ centerLine)) r q / bondiC D r q) *
        (partialV ((P \ centerLine)) φ q / partialV ((P \ centerLine)) r q)) p / partialV ((P \ centerLine)) r p := by
    rw [Calc.partialV_congr (s := bondiImage D r (P \ centerLine)) hF3 hmem]
    exact (pull_at hΛ h hSU0 hP hpast hv hp dG1).1
  rw [hUX, hV3, val_W hΛ h hSU0 hP hpast hv hp]
  exact dn_B1 hs hp hpi (hcv p hp).1 (hcv p hp).2 hc.2.ne' hA hρ


end
end CriticalCollapse.Mgp282
