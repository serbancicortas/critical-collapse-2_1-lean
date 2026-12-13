module

public import CriticalCollapse.Proofs.Gt13.TriangleFlux
public import CriticalCollapse.Proofs.Gt13.Regularity

/-!
# GT-13(c): uniqueness with C1 boundary and C2 interior regularity

Source:. The GT-02(b) energy flux is pushed
onto a rectangle, so no second derivative at the centre is used.
-/

@[expose] public section

namespace CriticalCollapse.Gt13

open Set MeasureTheory intervalIntegral

/-- Graph node GT-13(c): a regular flat
solution with zero cone values vanishes on the entire closed model triangle. -/
theorem gt13_zeroCone_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {φ : ℝ × ℝ → ℝ}
    (hφ : RegularFlatSolution ℓ φ) (hc : ∀ v ∈ Icc 0 ℓ, φ (0, v) = 0) :
    EqOn φ 0 (domainOfDependence (ℓ / 2)) := by
  obtain ⟨hP, hQ⟩ := gt13_flux_continuous hℓ hφ
  have hcone : ∀ v ∈ Icc 0 ℓ, fluxU ℓ φ (0, v) = 0 := by
    intro v hv
    simp only [fluxU, gt13_zeroCone_derivative hℓ hφ.regular hc hv, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hcentre : ∀ v ∈ Icc 0 ℓ, fluxU ℓ φ (v, v) = fluxV ℓ φ (v, v) := by
    intro v _
    simp [fluxU, fluxV, flatRadius]
  have hQzero : ∀ V, 0 < V → V ≤ ℓ → ∀ u ∈ Icc 0 V, fluxV ℓ φ (u, V) = 0 := by
    intro V hV hVℓ u hu
    have hz := gt13_triangleFlux hV hVℓ hP hQ
      (fun p hp hpu hpv => (gt13_flux_divergence hφ ⟨hp, hpu, hpv⟩).1)
      (fun p hp hpu hpv => (gt13_flux_divergence hφ ⟨hp, hpu, hpv⟩).2.1)
      (fun p hp hpu hpv => (gt13_flux_divergence hφ ⟨hp, hpu, hpv⟩).2.2)
      hcone hcentre
    have hm : MapsTo (fun x : ℝ => (x * V, V)) (Icc 0 1) (domainOfDependence (ℓ / 2)) := by
      intro x hx
      exact ⟨mul_nonneg hx.1 hV.le, by nlinarith [hx.2], by linarith⟩
    have hcont : ContinuousOn (fun x => V * fluxV ℓ φ (x * V, V)) (Icc 0 1) :=
      continuousOn_const.mul (hQ.comp (by fun_prop) hm)
    have hnn : ∀ x ∈ Icc 0 1, 0 ≤ V * fluxV ℓ φ (x * V, V) := by
      intro x hx
      unfold fluxV flatRadius
      exact mul_nonneg hV.le (mul_nonneg (by nlinarith [hx.2]) (sq_nonneg _))
    have hzero := gt13_nonnegative_zero_integral hcont hnn hz
    have hx : u / V ∈ Icc 0 1 := ⟨div_nonneg hu.1 hV.le, (div_le_one hV).2 hu.2⟩
    have he := hzero hx
    dsimp only [Pi.zero_apply] at he
    rw [div_mul_cancel₀ u hV.ne'] at he
    exact (mul_eq_zero.mp he).resolve_left hV.ne'
  have huZero : ∀ V, 0 < V → V ≤ ℓ → ∀ u ∈ Ico 0 V,
      partialU (domainOfDependence (ℓ / 2)) φ (u, V) = 0 := by
    intro V hV hVℓ u hu
    have he := hQzero V hV hVℓ u ⟨hu.1, hu.2.le⟩
    unfold fluxV at he
    have hr : flatRadius (u, V) ≠ 0 := by unfold flatRadius; dsimp; linarith [hu.2]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hr)
  intro p hp
  change 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * (ℓ / 2) at hp
  have hv : p.2 ∈ Icc 0 ℓ := ⟨hp.1.trans hp.2.1, by linarith [hp.2.2]⟩
  rcases hv.1.eq_or_lt with hz | hV
  · have hu : p.1 = 0 := by linarith [hp.1, hp.2.1]
    have hp0 : p = (0, 0) := by ext <;> simp_all
    rw [hp0]
    exact hc 0 ⟨le_rfl, hℓ.le⟩
  · let f : ℝ → ℝ := fun u => φ (u, p.2)
    have hd : ∀ u ∈ Icc 0 p.2, HasDerivWithinAt f
        (partialU (domainOfDependence (ℓ / 2)) φ (u, p.2)) (Icc 0 p.2) u :=
      fun u hu => gt13_ingoingTrace_derivative hv hφ.regular hu
    have he := eq_of_derivWithin_eq (fun u hu => (hd u hu).differentiableWithinAt)
      (differentiableOn_const (0 : ℝ) : DifferentiableOn ℝ (fun _ : ℝ => (0 : ℝ)) (Icc 0 p.2))
      (fun u hu => by
        rw [(hd u (mem_Icc_of_Ico hu)).derivWithin (uniqueDiffOn_Icc hV u (mem_Icc_of_Ico hu)),
          huZero p.2 hV hv.2 u hu]
        exact ((hasDerivWithinAt_const u (Icc 0 p.2) (0 : ℝ)).derivWithin
          (uniqueDiffOn_Icc hV u (mem_Icc_of_Ico hu))).symm)
      (hc p.2 hv)
    exact he p.1 ⟨hp.1, hp.2.1⟩

/-- Graph node GT-13(c): two solutions
that are C2 in the interior and C1 up to the centre, with identical cone
values, coincide everywhere in the frozen closed model triangle. -/
theorem gt13_regular_unique {ℓ : ℝ} (hℓ : 0 < ℓ) {φ ψ : ℝ × ℝ → ℝ}
    (hφ : RegularFlatSolution ℓ φ) (hψ : RegularFlatSolution ℓ ψ)
    (hc : ∀ v ∈ Icc 0 ℓ, φ (0, v) = ψ (0, v)) :
    EqOn φ ψ (domainOfDependence (ℓ / 2)) := by
  have hz := gt13_zeroCone_zero hℓ (gt13_regular_sub hφ hψ)
    (fun v hv => sub_eq_zero.mpr (hc v hv))
  intro p hp
  exact sub_eq_zero.mp (hz hp)

end CriticalCollapse.Gt13
