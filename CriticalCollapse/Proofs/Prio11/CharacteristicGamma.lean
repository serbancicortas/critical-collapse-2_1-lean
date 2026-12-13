module

public import CriticalCollapse.Proofs.Eps290.ConeGamma
public import CriticalCollapse.Proofs.Eps290.ExteriorLapse

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.Prio11
open Set

/-- Source L.2322-2328 and L.2342: the prescribed exterior lapse ODE
implies the quotient-lapse equation on the entire closed cone, including
zero. Only the one-dimensional characteristic data are used. -/
theorem characteristic_logGamma_derivative {a b ε : ℝ} (hab : a < b)
    {r φ Ω : ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (Icc a b))
    (hΩ : ∀ x ∈ Icc a b, 0 < Ω x)
    (hrv : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x)
    (hODE : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun t => Real.log (Ω t))
        (Eps290.exteriorLapseCoefficient a b ε r φ x) (Icc a b) x) :
    ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun t => Real.log (Ω t / derivWithin r (Icc a b) t))
        (r x*((1-ε)*derivWithin φ (Icc a b) x)^2/derivWithin r (Icc a b) x)
        (Icc a b) x := by
  have hrd : ContDiffOn ℝ 1 (derivWithin r (Icc a b)) (Icc a b) :=
    hr.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  intro x hx
  have hd := ((hrd.differentiableOn (by norm_num) x hx).hasDerivWithinAt).log
    (hrv x hx).ne'
  have heq : ∀ t ∈ Icc a b,
      Real.log (Ω t/derivWithin r (Icc a b) t) =
        Real.log (Ω t)-Real.log (derivWithin r (Icc a b) t) :=
    fun t ht => Real.log_div (hΩ t ht).ne' (hrv t ht).ne'
  have h := ((hODE x hx).sub hd).congr heq (heq x hx)
  convert h using 1
  unfold Eps290.exteriorLapseCoefficient
  field_simp
  ring

/-- Source L.2322-2328 and L.2342: the exterior quotient-lapse scaling
propagates from the overlap endpoint by the two prescribed Raychaudhuri
ODEs. The initial value is an overlap datum for this local helper. -/
theorem characteristic_gamma_scaling {a b ε : ℝ} (hab : a < b)
    {r φ Ω Ωε : ℝ → ℝ} (hr : ContDiffOn ℝ 2 r (Icc a b))
    (hΩ : ∀ x ∈ Icc a b, 0 < Ω x) (hΩε : ∀ x ∈ Icc a b, 0 < Ωε x)
    (hrv : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x)
    (hODE : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => Real.log (Ω t))
      (Eps290.exteriorLapseCoefficient a b 0 r φ x) (Icc a b) x)
    (hODEε : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => Real.log (Ωε t))
      (Eps290.exteriorLapseCoefficient a b ε r φ x) (Icc a b) x)
    (hinit : Real.log (Ωε a/derivWithin r (Icc a b) a) =
      (1-ε)^2*Real.log (Ω a/derivWithin r (Icc a b) a)+ε*(2-ε)*Real.log 2) :
    ∀ x ∈ Icc a b, Real.log (Ωε x/derivWithin r (Icc a b) x) =
      (1-ε)^2*Real.log (Ω x/derivWithin r (Icc a b) x)+ε*(2-ε)*Real.log 2 := by
  have hb := characteristic_logGamma_derivative hab hr hΩ hrv hODE
  have he := characteristic_logGamma_derivative hab hr hΩε hrv hODEε
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt
      (fun t => (1-ε)^2*Real.log (Ω t/derivWithin r (Icc a b) t)+ε*(2-ε)*Real.log 2)
      (r x*((1-ε)*derivWithin φ (Icc a b) x)^2/derivWithin r (Icc a b) x)
      (Icc a b) x := by
    intro x hx
    convert ((hb x hx).const_mul ((1-ε)^2)).add_const (ε*(2-ε)*Real.log 2) using 1
    ring
  exact eq_of_has_deriv_right_eq
    (fun x hx => (he x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    (fun x hx => (he x hx).continuousWithinAt)
    (fun x hx => (hd x hx).continuousWithinAt) hinit

/-- Source L.2311-2328 and L.2342: both source lapse ODEs, vertex gauge,
and the common positive outgoing-chart multiplier imply the full exterior
lapse identity. The overlap initial quotient identity is derived internally.
No perturbed spacetime solution or lapse-scaling premise is required. -/
theorem twoChart_characteristic_lapse {u VC V₀ vC ε J : ℝ}
    (hu : u < 0) (hVCV₀ : VC < V₀) (hvC : vC ∈ Ico u 0) (hJ : 0 < J)
    {rI φI ΩI ΩIε r φ Ω Ωε : ℝ → ℝ}
    (hrI : ContDiffOn ℝ 2 rI (Ico u 0)) (hr : ContDiffOn ℝ 2 r (Icc VC V₀))
    (hΩI : ∀ x ∈ Ico u 0, 0 < ΩI x) (hΩIε : ∀ x ∈ Ico u 0, 0 < ΩIε x)
    (hΩ : ∀ x ∈ Icc VC V₀, 0 < Ω x) (hΩε : ∀ x ∈ Icc VC V₀, 0 < Ωε x)
    (hrvI : ∀ x ∈ Ico u 0, 0 < derivWithin rI (Ico u 0) x)
    (hrv : ∀ x ∈ Icc VC V₀, 0 < derivWithin r (Icc VC V₀) x)
    (hODEI : ∀ x ∈ Ico u 0, HasDerivWithinAt (fun t => Real.log (ΩI t))
      (Eps290.interiorLapseCoefficient u 0 rI φI x) (Ico u 0) x)
    (hODEIε : ∀ x ∈ Ico u 0, HasDerivWithinAt (fun t => Real.log (ΩIε t))
      (Eps290.interiorLapseCoefficient u ε rI φI x) (Ico u 0) x)
    (hODE : ∀ x ∈ Icc VC V₀, HasDerivWithinAt (fun t => Real.log (Ω t))
      (Eps290.exteriorLapseCoefficient VC V₀ 0 r φ x) (Icc VC V₀) x)
    (hODEε : ∀ x ∈ Icc VC V₀, HasDerivWithinAt (fun t => Real.log (Ωε t))
      (Eps290.exteriorLapseCoefficient VC V₀ ε r φ x) (Icc VC V₀) x)
    (hbase : ΩI u = 1) (hbaseε : ΩIε u = 1)
    (hrbase : derivWithin rI (Ico u 0) u = 1/2)
    (hmatch : Ω VC = J*ΩI vC) (hmatchε : Ωε VC = J*ΩIε vC)
    (hrmatch : derivWithin r (Icc VC V₀) VC = J*derivWithin rI (Ico u 0) vC) :
    ∀ x ∈ Icc VC V₀,
      Real.log (Ωε x/derivWithin r (Icc VC V₀) x) =
        (1-ε)^2*Real.log (Ω x/derivWithin r (Icc VC V₀) x)+ε*(2-ε)*Real.log 2 ∧
      Real.log (Ωε x) = Real.log (Ω x)-
        ε*(2-ε)*Real.log (Ω x/derivWithin r (Icc VC V₀) x)+ε*(2-ε)*Real.log 2 := by
  have hi := Eps290.gammaFormulaOnCEps_of_characteristicODEs hu hrI hΩI hΩIε hrvI
    hODEI hODEIε hbase hbaseε hrbase vC hvC
  have hinit : Real.log (Ωε VC/derivWithin r (Icc VC V₀) VC) =
      (1-ε)^2*Real.log (Ω VC/derivWithin r (Icc VC V₀) VC)+ε*(2-ε)*Real.log 2 := by
    rw [hmatch,hmatchε,hrmatch,mul_div_mul_left _ _ hJ.ne',mul_div_mul_left _ _ hJ.ne']
    exact hi
  have he := characteristic_gamma_scaling hVCV₀ hr hΩ hΩε hrv hODE hODEε hinit
  intro x hx
  refine ⟨he x hx,?_⟩
  have hh := he x hx
  rw [Real.log_div (hΩε x hx).ne' (hrv x hx).ne',
    Real.log_div (hΩ x hx).ne' (hrv x hx).ne'] at hh
  rw [Real.log_div (hΩ x hx).ne' (hrv x hx).ne']
  nlinarith [hh]

end CriticalCollapse.Prio11
