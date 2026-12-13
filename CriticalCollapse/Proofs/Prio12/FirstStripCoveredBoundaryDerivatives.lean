module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripCurveScalarError

@[expose] public section

namespace CriticalCollapse.Prio12
open Set NCData DoubleNull Elem EpsChainB

/-- RR-64-B1, RR64B-CLOSE §§3.1–3.3. The scalar error derivatives
at a covered matching point use the physical matching derivatives
and the outgoing chart Jacobian. -/
theorem rr64b1_coveredCurveFluxDerivative {c eps : ℝ}
    (ha : (cEps c eps)^2 < 1)
    {D R B : Set (ℝ × ℝ)} {φ Φ : ℝ × ℝ → ℝ}
    (hBD : B ⊆ D) (hBR : B ⊆ R) (hB : UniqueDiffOn ℝ B)
    (hφ : DifferentiableOn ℝ φ D) (hΦ : DifferentiableOn ℝ Φ R)
    (hNeg : ∀ p ∈ B, p.2 < 0) {p : ℝ × ℝ} (hp : p ∈ B) :
    let a := (cEps c eps)^2
    let b := 1-a
    let m := 1/(2*b)
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' B
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let ψ := fun q => φ (w q)-Φ (w q)
    let V := negativePowerChart b p.2
    partialU E ψ (p.1,V) = partialU D φ p-partialU R Φ p ∧
      partialV E ψ (p.1,V) =
        2*m*|V|^(2*m-1) * (partialV D φ p-partialV R Φ p) := by
  intro a b m E w ψ V
  have hb : 0 < b := sub_pos.mpr ha
  have hv := hNeg p hp
  have hφB := hφ.mono hBD
  have hΦB := hΦ.mono hBR
  have hs := negativePowerChart_partials hb hNeg hB hp (hφB.sub hΦB _ hp)
  have hu' : partialU E ψ (p.1,V) = partialU B (fun q => φ q-Φ q) p := hs.1
  have hv' : partialV E ψ (p.1,V) =
      (b*(-p.2)^(b-1))⁻¹*partialV B (fun q => φ q-Φ q) p := hs.2
  have hJ : (b*(-p.2)^(b-1))⁻¹ = 2*m*|V|^(2*m-1) := by
    have hvV : |V| = |p.2|^b := by
      change |-(-p.2)^b| = _
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hv).le _),abs_of_neg hv]
    have hpow : |V|^(2*m-1) = |p.2|^a := by
      rw [hvV,← Real.rpow_mul (abs_nonneg _)]
      congr 1
      dsimp [m]
      field_simp [hb.ne']
      dsimp [b]
      ring
    rw [hpow,← abs_of_neg hv]
    have H := firstStripPower_reciprocalJacobian (c := c) (eps := eps) (v := p.2) ha
    dsimp only at H
    rw [firstStripPower_exponent ha] at H
    exact H.symm
  rw [hu',hv',DoubleNull.partialU_sub (hB _ hp) (hφB _ hp) (hΦB _ hp),
    DoubleNull.partialV_sub (hB _ hp) (hφB _ hp) (hΦB _ hp),hJ,
    Model2.partialU_subset hBD hB hp (hφ p (hBD hp)),
    Model2.partialV_subset hBD hB hp (hφ p (hBD hp)),
    Model2.partialU_subset hBR hB hp (hΦ p (hBR hp)),
    Model2.partialV_subset hBR hB hp (hΦ p (hBR hp))]
  exact ⟨rfl,rfl⟩

end CriticalCollapse.Prio12
