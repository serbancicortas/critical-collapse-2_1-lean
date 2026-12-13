module

public import CriticalCollapse.Proofs.GtCt14d.ScalarSource
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set

/-- Graph node BNC-05#compactness:
rewrite the logarithmic lapse equation and BOTH Raychaudhuri flux
derivatives as continuous expressions in the lapse/radius C2 jets.
Thus passage to a limit of the original lapse does not require an
extra log-lapse convergence hypothesis. -/
theorem bnc05_lapse_jet_algebra {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {Ω r : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 2 Ω D) (hr : ContDiffOn ℝ 2 r D)
    (hpos : ∀ p ∈ D, 0 < Ω p) :
    ∀ p ∈ D,
      partialU D (partialV D (fun q => Real.log (Ω q))) p =
        -(Ω p)⁻¹*(Ω p)⁻¹*partialU D Ω p*partialV D Ω p+
          (Ω p)⁻¹*partialU D (partialV D Ω) p ∧
      partialU D (fun q => (Ω q)⁻¹*partialU D r q) p =
        -(Ω p)⁻¹*(Ω p)⁻¹*partialU D Ω p*partialU D r p+
          (Ω p)⁻¹*partialU D (partialU D r) p ∧
      partialV D (fun q => (Ω q)⁻¹*partialV D r q) p =
        -(Ω p)⁻¹*(Ω p)⁻¹*partialV D Ω p*partialV D r p+
          (Ω p)⁻¹*partialV D (partialV D r) p := by
  have hΩd := hΩ.differentiableOn (by norm_num : (2:WithTop ℕ∞) ≠ 0)
  have hi : ContDiffOn ℝ 2 (fun p => (Ω p)⁻¹) D := hΩ.inv (fun p hp => (hpos p hp).ne')
  have hdU := (Calc.contDiffOn_partialU hD hr).differentiableOn (by norm_num : (1:WithTop ℕ∞) ≠ 0)
  have hdV := (Calc.contDiffOn_partialV hD hr).differentiableOn (by norm_num : (1:WithTop ℕ∞) ≠ 0)
  have hiU (p : ℝ × ℝ) (hp : p ∈ D) :
      partialU D (fun q => (Ω q)⁻¹) p = -(Ω p)⁻¹*(Ω p)⁻¹*partialU D Ω p := by
    simpa [Loc4b.pd] using GtCt14.pd_inv hD hΩd true hp (hpos p hp).ne'
  have hiV (p : ℝ × ℝ) (hp : p ∈ D) :
      partialV D (fun q => (Ω q)⁻¹) p = -(Ω p)⁻¹*(Ω p)⁻¹*partialV D Ω p := by
    simpa [Loc4b.pd] using GtCt14.pd_inv hD hΩd false hp (hpos p hp).ne'
  have heLog : EqOn (partialV D (fun q => Real.log (Ω q)))
      (fun q => (Ω q)⁻¹*partialV D Ω q) D := by
    intro p hp
    simp [partialV,fderivWithin.log (hΩd p hp) (hpos p hp).ne' (hD p hp)]
  intro p hp
  have hid := hi.differentiableOn (by norm_num : (2:WithTop ℕ∞) ≠ 0) p hp
  refine ⟨?_,?_,?_⟩
  · rw [Calc.partialU_congr heLog hp,DoubleNull.partialU_mul (hD p hp) hid
      ((Calc.contDiffOn_partialV hD hΩ).differentiableOn (by norm_num) p hp),hiU p hp]
  · rw [DoubleNull.partialU_mul (hD p hp) hid (hdU p hp),hiU p hp]
  · rw [DoubleNull.partialV_mul (hD p hp) hid (hdV p hp),hiV p hp]

end CriticalCollapse.BnChainD
