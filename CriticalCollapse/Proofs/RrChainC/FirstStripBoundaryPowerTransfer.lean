module

public import CriticalCollapse.Proofs.Prio12.FirstStripCoveredBoundaryDerivatives
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Elem NCData EpsChainB

/-- RR-64-B1, RR64B-CLOSE §3.1. The errors of a differentiable
representative of the clipped approximation give the exact boundary
derivatives of the original scalar error on the covered power strip. -/
theorem rr64b1_boundaryPowerTransfer {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (he : 0 < eps) (hd : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    {D B : Set (ℝ × ℝ)} {r φ Φ : ℝ × ℝ → ℝ} :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps t}
    let R := regionII d Λ uIn
    let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
      partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
    let φC := fun u => φ (u,vCurve d Λ u)
    let T := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' B
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let ψ := fun q => φ (w q) - phiA d Λ θ φC (w q)
    B ⊆ S → B ⊆ D → UniqueDiffOn ℝ B → DifferentiableOn ℝ φ D → DifferentiableOn ℝ Φ R →
    EqOn Φ (phiA d Λ θ φC) {p | p.1 ∈ Icc uIn t ∧
      p.2 ∈ Icc (vCurve d Λ p.1) (vCurve d Λ t)} →
    ∀ u, (u,vCurve d Λ u) ∈ B →
      let z := (u,vCurve d Λ u)
      let V := negativePowerChart b z.2
      partialU T ψ (u,V) = partialU D φ z-partialU R Φ z ∧
      partialV T ψ (u,V) = 2*m*|V|^(2*m-1)*(partialV D φ z-partialV R Φ z) := by
  intro t d b m S R θ φC T w ψ hBS hBD hB hφ hΦ hEq u hu z V
  have ht := uEps_neg he
  have hb := sub_pos.mpr ha
  have hNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he hd p (hBS hp)
  have hBR : B ⊆ R := fun p hp =>
    Eps290.regionIIEps_mem_regionII ht (hBS hp).1 (hNeg p hp)
  have hCurve := congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps)
  let g := fun q => φ (w q)-Φ (w q)
  have hSame : EqOn ψ g T := by
    rintro _ ⟨p,hp,rfl⟩
    have hw : w (p.1,negativePowerChart b p.2) = p := by
      exact Prod.ext rfl (negativePowerChart_inverse (show b ≠ 0 from hb.ne') (hNeg p hp))
    have hS := hBS hp
    have hPrescribed : p ∈ {p | p.1 ∈ Icc uIn t ∧
        p.2 ∈ Icc (vCurve d Λ p.1) (vCurve d Λ t)} :=
      ⟨⟨hS.1.1,hS.1.2.1⟩,⟨hCurve p.1 ▸ hS.1.2.2.1,hCurve t ▸ hS.2⟩⟩
    simp only [ψ,g,hw,hEq hPrescribed]
  have hT : (u,V) ∈ T := ⟨z,hu,rfl⟩
  obtain ⟨hU,hV⟩ := Prio12.rr64b1_coveredCurveFluxDerivative (c := c) (eps := eps)
    ha hBD hBR hB hφ hΦ hNeg hu
  rw [DoubleNull.partialU_congr hSame hT,DoubleNull.partialV_congr hSame hT]
  exact ⟨hU,hV⟩

end CriticalCollapse.RrChainC
