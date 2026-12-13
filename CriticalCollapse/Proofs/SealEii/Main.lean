module

public import CriticalCollapse.Proofs.Eii303.Main
public import CriticalCollapse.Proofs.RiiOwnerA.ApproxRegularity

@[expose] public section

namespace CriticalCollapse.SealEii

open Set

/-- Graph node P:energy-estimates-ii-proposition (arXiv v1 L.1538–1590):
the exact frozen Region II energy estimate, assembled from the landed energy
identities, boundary bounds, approximate-field regularity and chart wave equation. -/
theorem regionIIEnergyEstimate_proof (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ A > 0, ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let D := regionIIRect n c Λ uIn p.1 p.2
      let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
      let S := RI ∪ Dv
      let α := alphaC c
      let κ := kappaLN n c Λ
      let N : ℝ := n
      let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
      let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
          partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let Fa : ℝ × ℝ → ℝ := fun q =>
        2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
          (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
      let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
      let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
      let Err : ℝ × ℝ → ℝ := fun q =>
        -Fa (w q) -
          ((r (w q))⁻¹ * partialU S r (w q) - (-(w q).1 / 2)⁻¹ * (-(1 / 2))) *
            partialV S φ (w q) -
          ((r (w q))⁻¹ * partialV S r (w q) - (-(w q).1 / 2)⁻¹ * dvRA c Λ (w q)) *
            partialU S φ (w q)
      let dU := partialU D ψ
      let dV := partialV D ψ
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω2 r φ) →
      IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
      (∀ q ∈ Dv, 0 < r q) →
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      -- `a priori estimate dV psi`
      (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
          (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * dV (u', W) ^ 2) ≤
        C * (|p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
          ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
            (κ * |u'| ^ (c ^ 2 + 1) * |dU (u', W) * dV (u', W)| +
              N * |u'|⁻¹ * |W| ^ (2 * N - 1) * |dU (u', W) * dV (u', W)| +
              N * |W| ^ (2 * N - 1) * |Err (u', W) * dV (u', W)|)) ∧
      -- `a priori estimate du psi`
      (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) ≤
        C * (|p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
          ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
            (|u'| ^ (c ^ 2 - 1) * |dU (u', W) * dV (u', W)| +
              |u'| ^ (c ^ 2) * |W| ^ (2 * N - 1) * |Err (u', W) * dU (u', W)|)) := by
  intro A hA
  obtain ⟨Ua, hUa, Ha⟩ := RiiOwnerA.approximate_field_contDiff n hn Λ hΛ A hA
  obtain ⟨Ue, hUe, C, hC, He⟩ :=
    Eii303.energyEstimatesIIProposition_of_curveData n hn Λ hΛ A hA
  refine ⟨min Ua Ue, lt_min hUa hUe, C, hC, ?_⟩
  intro uIn huIn p hp Ω2 r φ RI R D Dv S α κ N VC uC θC φC φa Fa w ψ Err dU dV
    hRI hS hr hdata
  have huIn_a : uIn ∈ Ico (-Ua) 0 :=
    ⟨by linarith [huIn.1, min_le_left Ua Ue], huIn.2⟩
  have huIn_e : uIn ∈ Ico (-Ue) 0 :=
    ⟨by linarith [huIn.1, min_le_right Ua Ue], huIn.2⟩
  have hRI2 : IsDoubleNullSolution 2 Λ RI Ω2 r φ := hRI 2 le_rfl
  have hn1 : 1 ≤ n := by omega
  by_cases hnd : VC p.1 < p.2
  · have hφa : ContDiffOn ℝ 2 φa R := Ha c hcn uIn huIn_a Ω2 r φ hRI2 hdata
    have hD : UniqueDiffOn ℝ D := (SmallB151.regionIIRect_geometry hn hcn hΛ hp hnd).1
    have hmapR : MapsTo (Eiib299.chartW n) D R :=
      Eiib299.chartW_mapsTo_regionII hn1 c Λ uIn p.1 p.2
    have hmapS : MapsTo (Eiib299.chartW n) D S := by
      intro q hq
      exact Or.inr ⟨q, hq, rfl⟩
    have hneg : ∀ q ∈ D, q.2 < 0 := by
      intro q hq
      exact ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq.1).2.2.2
    have hrne : ∀ q ∈ D, r (Eiib299.chartW n q) ≠ 0 := by
      intro q hq
      exact (hr _ ⟨q, hq, rfl⟩).ne'
    obtain ⟨hψ, hEq⟩ := RiiOwnerA.differenceEquationPsi_actual_chart hn hcn hΛ
      hD hS hmapS hmapR hneg hφa hrne
    let a : ℝ × ℝ → ℝ := fun q =>
      (r q)⁻¹ * partialU S r q - (-q.1 / 2)⁻¹ * (-(1 / 2))
    let b : ℝ × ℝ → ℝ := fun q =>
      (r q)⁻¹ * partialV S r q - (-q.1 / 2)⁻¹ * dvRA c Λ q
    have hErr := Riia291.differenceEquationPsi_chart_error_identity hn hD hneg hmapS hmapR
      (Fa := Fa) (a := a) (b := b)
      (hS.2.2.2.2.1.differentiableOn (by norm_num)) (hφa.differentiableOn (by norm_num))
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      push_cast
      rfl
    have heq : ∀ q ∈ D,
        2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
          (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
            partialU D ψ q = 2 * N * |q.2| ^ (2 * N - 1) * Err q := by
      intro q hq
      have H := (hEq q hq).trans (congrArg (fun z : ℝ => 2 * (n : ℝ) * z) (hErr q hq))
      simpa only [N, κ, ψ, w, Err, a, b, Eiib299.chartW,
        ← hcast, Real.rpow_natCast, mul_assoc] using H
    exact He c hcn uIn huIn_e p hp Ω2 r φ Err hRI2 hS hdata hψ heq
  · have hle := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.1
    have hdeg : VC p.1 = p.2 := le_antisymm hle (not_lt.mp hnd)
    obtain ⟨_, huC⟩ := SmallB151.regionIIRect_degenerate hn hcn hΛ hp hdeg
    have huC' : uC p.2 = p.1 := huC
    constructor
    · rw [hdeg, huC', intervalIntegral.integral_same, intervalIntegral.integral_same,
        intervalIntegral.integral_same, add_zero, add_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg p.1) _)
    · rw [huC', intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg p.1) _)

end CriticalCollapse.SealEii
