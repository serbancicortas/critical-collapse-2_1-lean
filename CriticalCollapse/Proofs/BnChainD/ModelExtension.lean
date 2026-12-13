module

public import CriticalCollapse.Proofs.BnChainD.ExhaustionLocality
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Model2.BNC03
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-05#extension:
the five actual equations extend from a dense uniquely differentiable
carrier to its C2 closure. Positive lapse and outgoing-slope lower
bounds persist with the same constants. The radius C3 clause of the
frozen C2 model follows from landed BNC-03. The multiplied scalar
equation is used at the centre, including the top vertex. -/
theorem bnc05_solution_on_closure {Λ m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    {s T : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ s) (hT : UniqueDiffOn ℝ T)
    (hacc : T ⊆ closure (interior T)) (hsT : s ⊆ T) (hTs : T ⊆ closure s)
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ s Ω r φ)
    (hΩ : ContDiffOn ℝ 2 Ω T) (hr : ContDiffOn ℝ 2 r T) (hφ : ContDiffOn ℝ 2 φ T)
    (hlowΩ : ∀ p ∈ s, m ≤ Ω p)
    (hlowr : ∀ p ∈ s, c ≤ partialV s r p) :
    IsDoubleNullSolution 2 Λ T Ω r φ ∧
      (∀ p ∈ T, m ≤ Ω p) ∧ (∀ p ∈ T, c ≤ partialV T r p) ∧
      (∀ p ∈ T, 0 < partialV T r p) := by
  have hlowΩT (p : ℝ × ℝ) (hp : p ∈ T) : m ≤ Ω p :=
    ContinuousWithinAt.closure_le (hTs hp) continuousWithinAt_const
      ((hΩ.continuousOn p hp).mono hsT) hlowΩ
  have hpos (p : ℝ × ℝ) (hp : p ∈ T) : 0 < Ω p := hm.trans_le (hlowΩT p hp)
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) T :=
    hΩ.log (fun p hp => (hpos p hp).ne')
  have hΩinv : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹) T :=
    (hΩ.of_le (by norm_num)).inv (fun p hp => (hpos p hp).ne')
  have cU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) : ContinuousOn (partialU T f) T :=
    (Calc.contDiffOn_partialU hT hf).continuousOn
  have cV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) : ContinuousOn (partialV T f) T :=
    (Calc.contDiffOn_partialV hT hf).continuousOn
  have cUV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) :
      ContinuousOn (partialU T (partialV T f)) T :=
    (Calc.contDiffOn_partialU hT (Calc.contDiffOn_partialV hT hf)).continuousOn
  have eU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) :
      EqOn (partialU s f) (partialU T f) s := fun p hp =>
    Model2.partialU_subset hsT hs hp (hf.differentiableOn (by norm_num) p (hsT hp))
  have eV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) :
      EqOn (partialV s f) (partialV T f) s := fun p hp =>
    Model2.partialV_subset hsT hs hp (hf.differentiableOn (by norm_num) p (hsT hp))
  have eUV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) :
      EqOn (partialU s (partialV s f)) (partialU T (partialV T f)) s := by
    intro p hp
    rw [Calc.partialU_congr (eV hf) hp]
    exact Model2.partialU_subset hsT hs hp
      ((Calc.contDiffOn_partialV hT hf).differentiableOn (by norm_num) p (hsT hp))
  have fluxU : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹*partialU T r p) T :=
    hΩinv.mul (Calc.contDiffOn_partialU hT hr)
  have fluxV : ContDiffOn ℝ 1 (fun p => (Ω p)⁻¹*partialV T r p) T :=
    hΩinv.mul (Calc.contDiffOn_partialV hT hr)
  have eFluxU : EqOn (partialU s (fun p => (Ω p)⁻¹*partialU s r p))
      (partialU T (fun p => (Ω p)⁻¹*partialU T r p)) s := by
    intro p hp
    have he : EqOn (fun q => (Ω q)⁻¹*partialU s r q)
        (fun q => (Ω q)⁻¹*partialU T r q) s := fun q hq => by dsimp only; rw [eU hr hq]
    rw [Calc.partialU_congr he hp]
    exact Model2.partialU_subset hsT hs hp (fluxU.differentiableOn (by norm_num) p (hsT hp))
  have eFluxV : EqOn (partialV s (fun p => (Ω p)⁻¹*partialV s r p))
      (partialV T (fun p => (Ω p)⁻¹*partialV T r p)) s := by
    intro p hp
    have he : EqOn (fun q => (Ω q)⁻¹*partialV s r q)
        (fun q => (Ω q)⁻¹*partialV T r q) s := fun q hq => by dsimp only; rw [eV hr hq]
    rw [Calc.partialV_congr he hp]
    exact Model2.partialV_subset hsT hs hp (fluxV.differentiableOn (by norm_num) p (hsT hp))
  have eq1 : EqOn (fun p => 2*r p*partialU T (partialV T φ) p)
      (fun p => -(partialU T r p*partialV T φ p)-partialV T r p*partialU T φ p) s := by
    intro p hp
    dsimp only
    rw [← eUV hφ hp,← eU hr hp,← eV hφ hp,← eV hr hp,← eU hφ hp]
    exact (hsol.2.2.2.2.2.2 p hp).1
  have eq2 : EqOn (fun p => 2*partialU T (partialV T r) p)
      (fun p => Λ*Ω p*r p) s := by
    intro p hp
    dsimp only
    rw [← eUV hr hp]
    exact (hsol.2.2.2.2.2.2 p hp).2.1
  have eq3 : EqOn (fun p => 2*partialU T (partialV T (fun q => Real.log (Ω q))) p)
      (fun p => -2*partialU T φ p*partialV T φ p+Λ*Ω p) s := by
    intro p hp
    dsimp only
    rw [← eUV hlog hp,← eU hφ hp,← eV hφ hp]
    exact (hsol.2.2.2.2.2.2 p hp).2.2.1
  have eq4 : EqOn (partialU T (fun p => (Ω p)⁻¹*partialU T r p))
      (fun p => -((Ω p)⁻¹*r p*(partialU T φ p)^2)) s := by
    intro p hp
    dsimp only
    rw [← eFluxU hp,← eU hφ hp]
    exact (hsol.2.2.2.2.2.2 p hp).2.2.2.1
  have eq5 : EqOn (partialV T (fun p => (Ω p)⁻¹*partialV T r p))
      (fun p => -((Ω p)⁻¹*r p*(partialV T φ p)^2)) s := by
    intro p hp
    dsimp only
    rw [← eFluxV hp,← eV hφ hp]
    exact (hsol.2.2.2.2.2.2 p hp).2.2.2.2
  have hmodel : IsDoubleNullSolution 2 Λ T Ω r φ := by
    apply Model2.bnc03_isDoubleNullSolution_two hT hacc hΩ hr hφ hpos
    intro p hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact eq1.of_subset_closure ((continuousOn_const.mul hr.continuousOn).mul (cUV hφ))
        (((cU hr).mul (cV hφ)).neg.sub ((cV hr).mul (cU hφ))) hsT hTs hp
    · exact eq2.of_subset_closure (continuousOn_const.mul (cUV hr))
        ((continuousOn_const.mul hΩ.continuousOn).mul hr.continuousOn) hsT hTs hp
    · exact eq3.of_subset_closure (continuousOn_const.mul (cUV hlog))
        (((continuousOn_const.mul (cU hφ)).mul (cV hφ)).add
          (continuousOn_const.mul hΩ.continuousOn)) hsT hTs hp
    · exact eq4.of_subset_closure (Calc.contDiffOn_partialU hT fluxU).continuousOn
        (((hΩinv.continuousOn.mul hr.continuousOn).mul ((cU hφ).pow 2)).neg) hsT hTs hp
    · exact eq5.of_subset_closure (Calc.contDiffOn_partialV hT fluxV).continuousOn
        (((hΩinv.continuousOn.mul hr.continuousOn).mul ((cV hφ).pow 2)).neg) hsT hTs hp
  have hlowrT (p : ℝ × ℝ) (hp : p ∈ T) : c ≤ partialV T r p :=
    ContinuousWithinAt.closure_le (hTs hp) continuousWithinAt_const
      ((cV hr p hp).mono hsT) (fun q hq => by rw [← eV hr hq]; exact hlowr q hq)
  exact ⟨hmodel,hlowΩT,hlowrT,fun p hp => hc.trans_le (hlowrT p hp)⟩

end CriticalCollapse.BnChainD
