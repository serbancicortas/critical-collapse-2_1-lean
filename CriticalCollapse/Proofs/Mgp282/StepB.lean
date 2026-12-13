module

public import CriticalCollapse.Proofs.Mgp282.StepA
public import CriticalCollapse.Proofs.Mgp282.StepBCalculus
public import CriticalCollapse.Proofs.Mgp282.Commute
public import CriticalCollapse.Proofs.Mgp282.Wave

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210 Mg155 Cont180

/-- Graph node MG-PSI-REG#stepB (MASS-GAP L588–599): each
term of (B1) has a continuous time derivative; its differentiated equation
(B1w), multiplied by r, is the classical identity E = 0, and all four
terms of E are continuous. Every derivative is within the Bondi image. -/
theorem mgPsiRegStepB {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    (ContDiffOn ℝ 1 (partialU U X) U ∧
      ContDiffOn ℝ 1 (fun q => q.2⁻¹ * w q) U ∧
      ContDiffOn ℝ 1 (fun q => q.2⁻¹ *
        partialV U (fun p => p.2 * gb p * X p) q) U) ∧
    (∀ q ∈ U, 2 * q.2 * partialU U (partialV U w) q + partialU U w q -
      partialV U (fun p => p.2 * gb p * partialV U w p) q -
      partialV U (fun p => sourceB U gb p * X p) q = 0) ∧
    (ContinuousOn (fun q => 2 * q.2 * partialU U (partialV U w) q) U ∧
      ContinuousOn (partialU U w) U ∧
      ContinuousOn (partialV U (fun p => p.2 * gb p * partialV U w p)) U ∧
      ContinuousOn (partialV U (fun p => sourceB U gb p * X p)) U) := by
  dsimp only
  let S := P \ centerLine
  let U := bondiImage D r S
  let X := bondiX D r φ S
  let w := bondiW D r φ S
  let gb := bondiGamBar D r S
  have hu : UniqueDiffOn ℝ U := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, hX, hXr, _, hw, hwr, _, hXuR, hwuR, hgb, hXru, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hgeo := mgPsiRegStepA_geometry hΛ h hP hpast hv hSU
  have hg2 : ContDiffOn ℝ 2 gb U := hgeo.1
  have hg1 : ContDiffOn ℝ 1 gb U := hg2.of_le (by norm_num)
  have hgr1 := DoubleNull.contDiffOn_partialV (n := 1) hg2 hu
  have hgu1 := DoubleNull.contDiffOn_partialU (n := 1) hg2 hu
  have hs := h.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ S := (hs.2.2.2.2.1.of_le
    (by exact_mod_cast hs.1)).mono (fun p hp => hP hp.1)
  have hφB2 : ContDiffOn ℝ 2 (BondiS210.bondiPullback D r S φ) U :=
    bondiPullback_contDiffOn (n := 2) hΛ h hP hpast hv (by have := hs.1; omega) hφ2
  have hX1 : ContDiffOn ℝ 1 X U := DoubleNull.contDiffOn_partialV (n := 1) hφB2 hu
  have hw1 : ContDiffOn ℝ 1 w U := DoubleNull.contDiffOn_partialU (n := 1) hφB2 hu
  have hXr1 : ContDiffOn ℝ 1 (partialV U X) U := by
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hu hXr.1 0
      (contDiffOn_zero.2 hXuR) (contDiffOn_zero.2 hXr.2)
  have hwr1 : ContDiffOn ℝ 1 (partialV U w) U := by
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hu hwr.1 0
      (contDiffOn_zero.2 hwuR) (contDiffOn_zero.2 hwr.2)
  have hXu : ∀ q ∈ U, partialU U X q = partialV U w q :=
    bondi_partials_commute hΛ h hP hpast hv hSU hφ2
  have hguv : ∀ q ∈ U, partialU U (partialV U gb) q = partialV U (partialU U gb) q :=
    bondi_partials_commute hΛ h hP hpast hv hSU
      (gammaBarSourceC2 hΛ h hP hpast hv hSU)
  have hrpos : ∀ q ∈ U, 0 < q.2 := by
    rintro _ ⟨p, hp, rfl⟩
    have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
    exact lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
  have hWave : ∀ q ∈ U, 2 * q.2 * partialV U w q + w q -
      (gb q * X q + q.2 * partialV U gb q * X q + q.2 * gb q * partialV U X q) = 0 := by
    intro q hq
    have hb := bondi_wave hΛ h hSU hP hpast hv q hq (hrpos q hq)
    rw [hXu q hq, radial_flux (hu q hq) (hgb.1 q hq) (hX.1 q hq)] at hb
    have hr0 := (hrpos q hq).ne'
    field_simp at hb
    nlinarith only [hb]
  have hrad1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.2) U := contDiffOn_snd
  have hflux1 : ContDiffOn ℝ 1 (partialV U (fun p => p.2 * gb p * X p)) U :=
    (((hg1.mul hX1).add ((hrad1.mul hgr1).mul hX1)).add
      ((hrad1.mul hg1).mul hXr1)).congr
        (fun q hq => radial_flux (hu q hq) (hgb.1 q hq) (hX.1 q hq))
  have hB1 : ContDiffOn ℝ 1 (sourceB U gb) U := hrad1.mul hgu1
  refine ⟨⟨hwr1.congr hXu, (hrad1.inv (fun q hq => (hrpos q hq).ne')).mul hw1,
    (hrad1.inv (fun q hq => (hrpos q hq).ne')).mul hflux1⟩,
    wave_timeDerivative hu hg2 hX.1 hw.1 hXr.1 hwr.1 hXu hXru hguv hWave, ?_⟩
  exact ⟨(continuousOn_const.mul continuous_snd.continuousOn).mul hwuR,
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hw1) hu).continuousOn,
    (DoubleNull.contDiffOn_partialV (n := 0)
      (by simpa using (hrad1.mul hg1).mul hwr1) hu).continuousOn,
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hB1.mul hX1) hu).continuousOn⟩

end CriticalCollapse.Mgp282
