module

public import Mathlib
public import CriticalCollapse.Model.DomainOfDependence

/-!
# GT-13(c): the triangular divergence argument

 uses the conserved r-weighted energy.
The substitution (x,y) -> (xy,y) maps a rectangle onto the characteristic
triangle. Its Piola transform makes all boundary fluxes except the final
ingoing flux vanish. Only continuity at the centre is required.
-/

@[expose] public section

namespace CriticalCollapse.Gt13

open Set MeasureTheory intervalIntegral

/--: the rectangular parametrisation of the
closed null triangle, with x in [0,1] and y in [0,V]. -/
def triangleMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * p.2, p.2)

/-- Graph node GT-13(c): the triangular map
takes the rectangle into the frozen model domain. -/
theorem gt13_triangleMap_mem {ℓ V : ℝ} (_hV : 0 ≤ V) (hVℓ : V ≤ ℓ)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0, 0) (1, V)) :
    triangleMap p ∈ domainOfDependence (ℓ / 2) := by
  change (0, 0) ≤ p ∧ p ≤ (1, V) at hp
  change 0 ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ p.2 ∧ p.2 ≤ 2 * (ℓ / 2)
  exact ⟨mul_nonneg hp.1.1 hp.1.2,
    by nlinarith [hp.2.1, hp.1.2], by linarith [hp.2.2]⟩

/-- Graph node GT-13(c): a divergence-free
continuous flux on the triangle, with zero cone flux and equal centre fluxes,
has zero total ingoing flux. Differentiability is required only off all edges. -/
theorem gt13_triangleFlux {ℓ V : ℝ} (hV : 0 < V) (hVℓ : V ≤ ℓ)
    {P Q : ℝ × ℝ → ℝ}
    (hP : ContinuousOn P (domainOfDependence (ℓ / 2)))
    (hQ : ContinuousOn Q (domainOfDependence (ℓ / 2)))
    (hdP : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < p.2 → p.2 < ℓ → DifferentiableAt ℝ P p)
    (hdQ : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < p.2 → p.2 < ℓ → DifferentiableAt ℝ Q p)
    (hdiv : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < p.2 → p.2 < ℓ →
      fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1) = 0)
    (hcone : ∀ v ∈ Icc 0 ℓ, P (0, v) = 0)
    (hcentre : ∀ v ∈ Icc 0 ℓ, P (v, v) = Q (v, v)) :
    ∫ x in (0 : ℝ)..1, V * Q (x * V, V) = 0 := by
  let R : Set (ℝ × ℝ) := Icc (0, 0) (1, V)
  let O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) V
  let A : ℝ × ℝ → ℝ := fun p => P (triangleMap p) - p.1 * Q (triangleMap p)
  let B : ℝ × ℝ → ℝ := fun p => p.2 * Q (triangleMap p)
  have hc : Continuous triangleMap := by unfold triangleMap; fun_prop
  have hm : MapsTo triangleMap R (domainOfDependence (ℓ / 2)) :=
    fun p hp => gt13_triangleMap_mem hV.le hVℓ hp
  have hAc : ContinuousOn A R := (hP.comp hc.continuousOn hm).sub
    (continuousOn_fst.mul (hQ.comp hc.continuousOn hm))
  have hBc : ContinuousOn B R := continuousOn_snd.mul (hQ.comp hc.continuousOn hm)
  have hder : ∀ p ∈ O, DifferentiableAt ℝ A p ∧ DifferentiableAt ℝ B p ∧
      fderiv ℝ A p (1, 0) + fderiv ℝ B p (0, 1) = 0 := by
    intro p hp
    have hu : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2.1
    have huv : p.1 * p.2 < p.2 := by nlinarith [hp.1.2, hp.2.1]
    have hv : p.2 < ℓ := hp.2.2.trans_le hVℓ
    have hpP := hdP (triangleMap p) hu huv hv
    have hpQ := hdQ (triangleMap p) hu huv hv
    have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    have hC : HasFDerivAt triangleMap
        (((p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      change HasFDerivAt (fun q : ℝ × ℝ => (q.1 * q.2, q.2)) _ p
      convert (hfst.mul hsnd).prodMk hsnd using 1; simp [add_comm]
    have hpa := hpP.hasFDerivAt.comp p hC
    have hqa := hpQ.hasFDerivAt.comp p hC
    have hA := hpa.sub (hfst.mul hqa)
    have hB := hsnd.mul hqa
    change HasFDerivAt A _ p at hA
    change HasFDerivAt B _ p at hB
    refine ⟨hA.differentiableAt, hB.differentiableAt, ?_⟩
    rw [hA.fderiv, hB.fderiv]
    have hd := hdiv (triangleMap p) hu huv hv
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add]
    have eq₁ : (p.2, 0) = p.2 • ((1, 0) : ℝ × ℝ) := by ext <;> simp
    have eq₂ : (p.1, 1) = p.1 • ((1, 0) : ℝ × ℝ) + (0, 1) := by ext <;> simp
    rw [eq₁, eq₂]
    simp only [map_smul, map_add, smul_eq_mul]
    linear_combination p.2 * hd
  let A' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p => if p ∈ O then fderiv ℝ A p else 0
  let B' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p => if p ∈ O then fderiv ℝ B p else 0
  have hz : ∀ p, A' p (1, 0) + B' p (0, 1) = 0 := by
    intro p
    by_cases hp : p ∈ O
    · simpa [A', B', hp] using (hder p hp).2.2
    · simp [A', B', hp]
  have hi : IntegrableOn (fun p => A' p (1, 0) + B' p (0, 1)) R := by
    simp only [hz]
    exact integrableOn_zero
  have hdt := integral_divergence_prod_Icc_of_hasFDerivAt_of_le A B A' B'
    (0, 0) (1, V) ⟨by norm_num, hV.le⟩ hAc hBc
    (fun p hp => by simpa [A', show p ∈ O from hp] using (hder p hp).1.hasFDerivAt)
    (fun p hp => by simpa [B', show p ∈ O from hp] using (hder p hp).2.1.hasFDerivAt) hi
  simp only [hz, MeasureTheory.integral_zero] at hdt
  have ha1 : ∫ y in (0 : ℝ)..V, A (1, y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Filter.Eventually.of_forall fun y hy => by
      have hy' : y ∈ Icc 0 ℓ := by
        rw [uIoc_of_le hV.le] at hy
        exact ⟨hy.1.le, hy.2.trans hVℓ⟩
      simp [A, triangleMap, hcentre y hy']
  have ha0 : ∫ y in (0 : ℝ)..V, A (0, y) = 0 := by
    apply intervalIntegral.integral_zero_ae
    exact Filter.Eventually.of_forall fun y hy => by
      have hy' : y ∈ Icc 0 ℓ := by
        rw [uIoc_of_le hV.le] at hy
        exact ⟨hy.1.le, hy.2.trans hVℓ⟩
      simp [A, triangleMap, hcone y hy']
  simpa only [B, triangleMap, zero_mul, mul_zero, intervalIntegral.integral_zero, ha1, ha0,
    sub_zero, add_zero] using hdt.symm

/-- Graph node GT-13(c): a continuous nonnegative
function on a nondegenerate interval with zero integral vanishes pointwise. -/
theorem gt13_nonnegative_zero_integral {H : ℝ → ℝ}
    (hc : ContinuousOn H (Icc 0 1)) (hn : ∀ x ∈ Icc 0 1, 0 ≤ H x)
    (hz : ∫ x in (0 : ℝ)..1, H x = 0) : EqOn H 0 (Icc 0 1) := by
  have hi : IntegrableOn H (Icc 0 1) volume := hc.integrableOn_Icc
  have hae : H =ᵐ[volume.restrict (Icc 0 1)] 0 := by
    apply (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae ?_ hi).mp
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact hz
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hn x hx
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) hae hc continuousOn_const

end CriticalCollapse.Gt13
