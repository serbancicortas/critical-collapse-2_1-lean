module

public import CriticalCollapse.Proofs.RrChainC.FirstStripClippedBoundaryEnergy
public import CriticalCollapse.Proofs.Prio12.FirstStripClosedScalarBoundary

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Elem NCData EpsChainB RrChainC Prio12

/-- RR64B-CLOSE §3.1. The finite physical matching rows imply both
moving boundary flux bounds on the covered power chart. The
approximation uses the ambient solution on the matching curve. -/
theorem rr64b1_ambientFiniteBoundary {n c Λ eps uIn H A : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (ha : 3/4 ≤ (cEps c eps)^2)
    (ha₁ : (cEps c eps)^2 < 1) (hH : 1 ≤ H) (hA : 0 ≤ A)
    {D B : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} :
    let t := uEps eps
    let d := cEps c eps
    let a := d^2
    let b := 1-a
    let m := 1/(2*b)
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let VC := fun x : ℝ => -(K*|x|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps t}
    let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
      partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
    let φC := fun u => φ (u,vCurve d Λ u)
    let T := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' B
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let ψ := fun q => φ (w q)-phiA d Λ θ φC (w q)
    3 ≤ m → m ≤ n → K ≤ H →
    0 < d → uIn < t → B ⊆ S → B ⊆ D → UniqueDiffOn ℝ B →
    UniqueDiffOn ℝ D → ContDiffOn ℝ 2 r D → ContDiffOn ℝ 2 φ D →
    Riid288.curveK d Λ ≤ H →
    (∀ u ∈ Icc uIn t,
      let z := (u,vCurve d Λ u)
      let X := |u|
      let Y := |z.2|
      z ∈ B ∧ 0 < r z ∧ 1/4 ≤ partialV D r z ∧ Y ≤ X ∧ X ≤ 1 ∧
      |r z-(z.2+X)/2| ≤ A*X^3 ∧
      |partialV D r z-1/2| ≤ A*X^β ∧
      |partialV D φ z-d/(Y+Real.sqrt (X*Y))| ≤ A*X^(1-alphaC d)) →
    let M := 3*((2*A+H)+4*(A+1/4)+(2*A+H)*(4*(A+1/4)))*(1+A)
    let C := 2*n*M*H^n+M
    ∀ p ∈ T,
      (∫ V in VC p.1..p.2, (partialV T ψ (uC V,V))^2) ≤
        (C^2*H^(2*n+1))*|p.1|^(2+(4*m-1)/(4*m^2)) ∧
      (∫ u in p.1..uC p.2, |u|^a*(partialU T ψ (u,VC u))^2) ≤
        (C^2*n)*|p.1|^((5*m-1)/(2*m^2)) := by
  intro t d a b m β K VC uC S θ φC T w ψ hm hmn hKH hd hIn hBS hBD hB hD hr hφ hK hCurve M C
  have ht := uEps_neg he
  obtain ⟨Φ,hΦ,hEq,hErr⟩ :=
    rr64A_closedScalarBoundary hd ha ha₁ hΛ hIn ht hA hK hD hr hφ (by
      intro u hu
      obtain ⟨hz,hrz,hν,hY,hX,hRad,hSlope,hScalar⟩ := hCurve u hu
      exact ⟨hBD hz,hrz,hν,hY,hX,hRad,hSlope,hScalar⟩)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine rr64b1_clippedBoundaryEnergy hΛ he ha ha₁ hH hM hm hmn hKH hBS hBD hB
    (hφ.differentiableOn (by norm_num)) (hΦ.differentiableOn one_ne_zero) hEq ?_
  intro u hu
  obtain ⟨hz,_,_,hY,_,_,_,_⟩ := hCurve u hu
  obtain ⟨_,_,hV,hU⟩ := hErr u hu
  have hScale : 0 ≤ ((2*A+H)+4*(A+1/4)+(2*A+H)*(4*(A+1/4)))*(1+A) := by positivity
  have hCoeff : (d^2+2) ≤ 3 := by linarith
  refine ⟨hz,hY,hV.trans ?_,hU.trans ?_⟩
  · gcongr
    dsimp only [M]
    nlinarith only [hScale]
  · gcongr
    dsimp only [M]
    nlinarith only [hScale,mul_le_mul_of_nonneg_right hCoeff hScale]

end CriticalCollapse.RrChainD
