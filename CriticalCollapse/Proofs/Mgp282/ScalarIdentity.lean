module

public import CriticalCollapse.Proofs.Mgp282.ScalarTransport
public import CriticalCollapse.Proofs.Mgp282.Potential
public import CriticalCollapse.Proofs.Mgp282.StepB

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210 Cont180 Mg155

/-- Graph node MG-S7-REG (MASS-GAP L354–357), classical jet clauses:
∂_rψ and ∂_r w are C¹ within the off-centre Bondi domain. Consequently
their restrictions to C¹ incoming generators are C¹. -/
theorem mgS7Reg_scalarJet {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    ContDiffOn ℝ 1 (partialV U (scalarPsi X)) U ∧ ContDiffOn ℝ 1 (partialV U w) U := by
  dsimp only
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, hX, hXr, _, _, hwr, _, hXu, hwu, _, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hXr1 : ContDiffOn ℝ 1 (partialV (bondiImage D r (P \ centerLine)) (bondiX D r φ (P \ centerLine)))
      (bondiImage D r (P \ centerLine)) := by
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hu hXr.1 0
      (contDiffOn_zero.2 hXu) (contDiffOn_zero.2 hXr.2)
  have hw1 : ContDiffOn ℝ 1 (partialV (bondiImage D r (P \ centerLine)) (bondiW D r φ (P \ centerLine)))
      (bondiImage D r (P \ centerLine)) := by
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hu hwr.1 0
      (contDiffOn_zero.2 hwu) (contDiffOn_zero.2 hwr.2)
  have hs := h.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ (P \ centerLine) :=
    (hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)).mono (fun p hp => hP hp.1)
  have hB2 := bondiPullback_contDiffOn (n := 2) hΛ h hP hpast hv (by have := hs.1; omega) hφ2
  have hX1 := DoubleNull.contDiffOn_partialV (n := 1) hB2 hu
  refine ⟨scalarPsi_partialV_C1 hu ?_ hX1 hXr1, hw1⟩
  rintro _ ⟨p, hp, rfl⟩
  have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
  exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))

/-- Graph node W2:identity-for-psi (MASS-GAP L367–371; WCC2 L1058–1075):
the classical ψ energy identity and its geometric potential coefficient,
on the off-centre Bondi image. The n derivative is the frozen time partial
minus gamma-bar/2 times the frozen radial partial, and the differentiated
jet is C¹ by mgS7Reg_scalarJet. -/
theorem w2IdentityForPsi {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let ps := scalarPsi X
    ∀ q ∈ U,
      ((partialU U (fun t => partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
        gb q / q.2 * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
        2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0) ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q = -|Λ| * gam q * ps q ^ 2 / q.2) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hr : ∀ q ∈ U, 0 < q.2 := by
    rintro _ ⟨p, hp, rfl⟩
    have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
    exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
  obtain ⟨_, hX, hXr, _, hw, hwr, _, _, _, hgb, hXru, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hg2 : ContDiffOn ℝ 2 gb U := (mgPsiRegStepA_geometry hΛ h hP hpast hv hSU).1
  have hgr := (DoubleNull.contDiffOn_partialV (n := 1) hg2 hu).differentiableOn (by norm_num)
  have hs := h.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ (P \ centerLine) :=
    (hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)).mono (fun p hp => hP hp.1)
  have hXu : ∀ q ∈ U, partialU U X q = partialV U w q :=
    bondi_partials_commute hΛ h hP hpast hv hSU hφ2
  have hWave : ∀ q ∈ U, 2 * q.2 * partialV U w q + w q -
      (gb q * X q + q.2 * partialV U gb q * X q + q.2 * gb q * partialV U X q) = 0 := by
    intro q hq
    have hb := bondi_wave hΛ h hSU hP hpast hv q hq (hr q hq)
    rw [hXu q hq, radial_flux (hu q hq) (hgb.1 q hq) (hX.1 q hq)] at hb
    have hr0 := (hr q hq).ne'
    field_simp at hb
    nlinarith only [hb]
  have hrad := wave_radialDerivative hu hgb.1 hgr hX.1 hXr.1 hw.1 hwr.1 hWave
  have hlin := scalarPsi_transport hu hr hX.1 hXr.1 hXu hXru hrad
  have hjet := (mgS7Reg_scalarJet hΛ h hf hP hpast hv hSU).1
  intro q hq
  have hp : DifferentiableWithinAt ℝ (scalarPsi X) U q :=
    (differentiableWithinAt_snd.rpow_const (Or.inr (by norm_num))).mul (hX.1 q hq)
  have hj := hjet.differentiableOn (by norm_num) q hq
  constructor
  · rw [DoubleNull.partialU_sq (hu q hq) hj, DoubleNull.partialV_sq (hu q hq) hj,
      DoubleNull.partialV_sq (hu q hq) hp]
    have hl := congrArg (fun t : ℝ => partialV U (scalarPsi X) q * t) (hlin q hq)
    have hr0 := (hr q hq).ne'
    field_simp at hl ⊢
    nlinarith only [hl]
  · have hpot := gammaBar_potential hΛ h hP hpast hv hSU q hq
    change partialV U gb q / q.2 - partialV U (partialV U gb) q = _
    rw [hpot]
    have hsq : scalarPsi X q ^ 2 = q.2 ^ 3 * X q ^ 2 := by
      unfold scalarPsi
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hr q hq).le]
      norm_num
    rw [hsq]
    have hr0 := (hr q hq).ne'
    field_simp
    ring

end CriticalCollapse.Mgp282
