module

public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.RiiOwnerC

open Set

/-- Analytic helper for #extension-to-C0-minus (arXiv v1 L.1880;
BRANCH-ZERO S3): all five frozen equations extend from a dense source domain to
its classical C3/C4/C3 extension. This includes both differentiated
Raychaudhuri fluxes. The extension equations are proved by continuity;
no equation on the larger domain is assumed. -/
theorem solution_of_dense_extension {R D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hRD : R ⊆ D) (hcl : D ⊆ closure R)
    (hR : IsDoubleNullSolution 3 Λ R Ω r φ)
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 3 Ω D)
    (hr : ContDiffOn ℝ 4 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hpos : ∀ p ∈ D, 0 < Ω p) : IsDoubleNullSolution 3 Λ D Ω r φ := by
  have hD2 : ContDiffOn ℝ 2 Ω D := hΩ.of_le (by norm_num)
  have hR2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hP2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by norm_num)
  have hL2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D :=
    hD2.log (fun p hp => (hpos p hp).ne')
  have hru : ContDiffOn ℝ 1 (partialU D r) D := Calc.contDiffOn_partialU hD hR2
  have hrv : ContDiffOn ℝ 1 (partialV D r) D := Calc.contDiffOn_partialV hD hR2
  have hpu : ContDiffOn ℝ 1 (partialU D φ) D := Calc.contDiffOn_partialU hD hP2
  have hpv : ContDiffOn ℝ 1 (partialV D φ) D := Calc.contDiffOn_partialV hD hP2
  have hpuv := (Calc.contDiffOn_partialU hD (Calc.contDiffOn_partialV hD hP2)).continuousOn
  have hruv := (Calc.contDiffOn_partialU hD (Calc.contDiffOn_partialV hD hR2)).continuousOn
  have hluv := (Calc.contDiffOn_partialU hD (Calc.contDiffOn_partialV hD hL2)).continuousOn
  have hi : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹) D :=
    (hD2.of_le (by norm_num)).inv (fun p hp => (hpos p hp).ne')
  have hfu := (Calc.contDiffOn_partialU hD (hi.mul hru)).continuousOn
  have hfv := (Calc.contDiffOn_partialV hD (hi.mul hrv)).continuousOn
  have patch (p : ℝ × ℝ) (hp : p ∈ R) :
      2 * r p * partialU D (partialV D φ) p =
        -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p ∧
      2 * partialU D (partialV D r) p = Λ * Ω p * r p ∧
      2 * partialU D (partialV D (fun q => Real.log (Ω q))) p =
        -2 * partialU D φ p * partialV D φ p + Λ * Ω p ∧
      partialU D (fun q => (Ω q)⁻¹ * partialU D r q) p =
        -((Ω p)⁻¹ * r p * partialU D φ p ^ 2) ∧
      partialV D (fun q => (Ω q)⁻¹ * partialV D r q) p =
        -((Ω p)⁻¹ * r p * partialV D φ p ^ 2) := by
    have hRd := hR.2.1
    have eU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
        EqOn (partialU R f) (partialU D f) R :=
      fun q hq => Model2.partialU_subset hRD hRd hq
        ((hf.differentiableOn (by norm_num)) q (hRD hq))
    have eV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
        EqOn (partialV R f) (partialV D f) R :=
      fun q hq => Model2.partialV_subset hRD hRd hq
        ((hf.differentiableOn (by norm_num)) q (hRD hq))
    have eUV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
        partialU R (partialV R f) p = partialU D (partialV D f) p := by
      rw [DoubleNull.partialU_congr (eV hf) hp]
      exact Model2.partialU_subset hRD hRd hp
        ((DoubleNull.contDiffOn_partialV (n := 1) hf hD).differentiableOn one_ne_zero p (hRD hp))
    have hΩ2 : ContDiffOn ℝ 2 Ω D := hΩ.of_le (by norm_num)
    have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
    have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by norm_num)
    have hl2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
      hΩ2.log (fun q hq => (hpos q hq).ne')
    have hi : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹) D :=
      (hΩ2.of_le (by norm_num)).inv (fun q hq => (hpos q hq).ne')
    have hfu : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹ * partialU D r q) D :=
      hi.mul (DoubleNull.contDiffOn_partialU hr2 hD)
    have hfv : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹ * partialV D r q) D :=
      hi.mul (DoubleNull.contDiffOn_partialV hr2 hD)
    have efu : partialU R (fun q => (Ω q)⁻¹ * partialU R r q) p =
        partialU D (fun q => (Ω q)⁻¹ * partialU D r q) p := by
      rw [DoubleNull.partialU_congr
        (show EqOn (fun q => (Ω q)⁻¹ * partialU R r q)
          (fun q => (Ω q)⁻¹ * partialU D r q) R from
          fun q hq => by dsimp only; rw [eU hr2 hq]) hp]
      exact Model2.partialU_subset hRD hRd hp
        (hfu.differentiableOn one_ne_zero p (hRD hp))
    have efv : partialV R (fun q => (Ω q)⁻¹ * partialV R r q) p =
        partialV D (fun q => (Ω q)⁻¹ * partialV D r q) p := by
      rw [DoubleNull.partialV_congr
        (show EqOn (fun q => (Ω q)⁻¹ * partialV R r q)
          (fun q => (Ω q)⁻¹ * partialV D r q) R from
          fun q hq => by dsimp only; rw [eV hr2 hq]) hp]
      exact Model2.partialV_subset hRD hRd hp
        (hfv.differentiableOn one_ne_zero p (hRD hp))
    have he := hR.2.2.2.2.2.2 p hp
    rw [eUV hφ2,eUV hr2,eUV hl2,eU hr2 hp,eV hr2 hp,
      eU hφ2 hp,eV hφ2 hp,efu,efv] at he
    exact he
  have extend {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D)
      (he : EqOn f g R) : EqOn f g D := he.of_subset_closure hf hg hRD hcl
  have eφ := extend
    ((continuousOn_const.mul hr.continuousOn).mul hpuv)
    (((hru.continuousOn.mul hpv.continuousOn).neg).sub
      (hrv.continuousOn.mul hpu.continuousOn)) (fun p hp => (patch p hp).1)
  have er := extend (continuousOn_const.mul hruv)
    ((continuousOn_const.mul hΩ.continuousOn).mul hr.continuousOn)
    (fun p hp => (patch p hp).2.1)
  have el := extend (continuousOn_const.mul hluv)
    (((continuousOn_const.mul hpu.continuousOn).mul hpv.continuousOn).add
      (continuousOn_const.mul hΩ.continuousOn)) (fun p hp => (patch p hp).2.2.1)
  have eu := extend hfu
    (((hi.continuousOn.mul hr.continuousOn).mul (hpu.continuousOn.pow 2)).neg)
    (fun p hp => (patch p hp).2.2.2.1)
  have ev := extend hfv
    (((hi.continuousOn.mul hr.continuousOn).mul (hpv.continuousOn.pow 2)).neg)
    (fun p hp => (patch p hp).2.2.2.2)
  exact ⟨by norm_num,hD,hΩ,hr,hφ,hpos,fun p hp =>
    ⟨eφ hp,er hp,el hp,eu hp,ev hp⟩⟩

end CriticalCollapse.RiiOwnerC
