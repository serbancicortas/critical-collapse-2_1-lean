module

public import CriticalCollapse.Proofs.RrChainB.FirstStripPointwiseRows
public import CriticalCollapse.Proofs.RrChainB.FirstStripScalarFlux

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set MeasureTheory DoubleNull NCData Elem EpsChainB

/-- RR-64-B1 (B1-φ, B1-Ωu and B1-uu), RR64B-CLOSE §§4.1–4.5.
The A1 energy bound supplies the outgoing scalar flux required by
the pointwise argument on the same closed power strip. -/
theorem rr64B1_pointwiseFromPowerEnergy
    (c Λ A M Cr Co : ℝ) (hΛ : Λ < 0)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hCr : 0 ≤ Cr) (hCo : 0 ≤ Co) :
    ∃ C > 0, ∀ {eps uIn : ℝ}, 0 < eps → -1 ≤ uIn → uIn < uEps eps →
      let a := (cEps c eps)^2
      let b := 1-a
      let m := 1/(2*b)
      let t := uEps eps
      let K := (curveCoeffEps c Λ eps)^b
      let E := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) ''
        {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps t}
      let VC := fun u => -(K*|u|^(2-alphaEps c eps))
      let uC := fun W : ℝ => -(|W|/K)^(1/(2-alphaEps c eps))
      let Q := fun p : ℝ × ℝ =>
        {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      3/4 ≤ a → a < 1 →
      ∀ Ω r φ Φ : ℝ × ℝ → ℝ,
      let g := partialV E (φ-Φ)
      IsDoubleNullSolution 3 Λ E Ω r φ → ContDiffOn ℝ 2 Φ E →
      (∀ p ∈ E, ((∫ V in VC p.1..p.2, (g (p.1,V))^2) +
        (∫ z in Q p, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume))) ≤
          (1/2)*|p.1|^(RiiEps.energyOne m)) →
      (∀ p ∈ E,
        |p.1|/4 ≤ r p ∧ r p ≤ |p.1| ∧ |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧
        |partialU E r p| ≤ 1 ∧
        |partialV E r p| ≤ Cr*(|p.1|^(a+2)+|p.2|^(2*m-1)) ∧ |Ω p| ≤ Co*|p.1|^a) →
      (∀ p ∈ E, |partialV E Φ p| ≤ M*(|p.1|^(-(1/2):ℝ))*|p.2|^(m-1)) →
      (∀ u ∈ Icc uIn t,
        let p := (u,negativePowerChart b (vCurveEps c Λ eps u))
        abs (partialU E φ p-cEps c eps/|u|) ≤ A*|u|^(1-a*(a+1)) ∧
        |Real.sqrt (r p)*partialV E φ p| ≤ A*|p.2|^(m-1) ∧
        |partialU E (fun q => Real.log (Ω q)) p| ≤ A*|u|^(-1:ℝ) ∧
        |partialU E (partialU E r) p| ≤ A*|u|) →
      ∀ p ∈ E,
        abs (partialU E φ p-cEps c eps/|p.1|) ≤ C*|p.1|^(1-a*(a+1)) ∧
        |partialV E φ p| ≤ C*(|p.2|^(m-1)*|p.1|^(-(1/2):ℝ)+|p.1|^(a+1)) ∧
        |partialU E (partialV E φ) p| ≤ C*(|p.2|^(m-1)*|p.1|^(-(3/2):ℝ)+|p.1|^a) ∧
        |partialU E (fun q => Real.log (Ω q)) p| ≤ C*|p.1|^(-1:ℝ) ∧
        |partialU E (partialU E r) p| ≤ C*|p.1| := by
  obtain ⟨C,hC,H⟩ := rr64B1_pointwiseRowsOnClosedStrip c Λ A M Cr Co hΛ hA hM hCr hCo
  refine ⟨C,hC,?_⟩
  intro eps uIn he hu hIn a b m t K E VC uC Q ha ha₁ Ω r φ Φ g hSol hΦ hEnergy hGeom hApprox hCurve
  have hφ := hSol.2.2.2.2.1
  have hD := hSol.2.1
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hSol₂ : IsDoubleNullSolution 2 Λ E Ω r φ :=
    ⟨by norm_num,hD,hSol.2.2.1.of_le (by norm_num),hSol.2.2.2.1.of_le (by norm_num),
      hφ.of_le (by norm_num),hSol.2.2.2.2.2⟩
  have hFlux := rr64B1_scalarFluxFromEnergy (uIn := uIn) (φ := φ) (Φ := Φ) hΛ he hd ha₁ hD
    (hφ.differentiableOn (by norm_num)) (hΦ.differentiableOn (by norm_num)) hEnergy
  exact H eps ha ha₁ uIn t hu hIn (uEps_neg he) Ω r φ Φ hSol₂
    (contDiffOn_partialV (n := 1) hΦ hD).continuousOn hGeom
    (fun p hp => (hApprox p hp).trans_eq (by ring)) hFlux hCurve

end CriticalCollapse.RrChainB
