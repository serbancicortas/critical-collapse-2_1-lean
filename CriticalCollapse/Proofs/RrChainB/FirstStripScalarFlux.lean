module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.RiiEps.RealBulk
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull NCData Elem EpsChainB

/-- Graph node RR-64-B1 (B1-A1 and B1-φ), RR64B-CLOSE §4.1. On the
actual power image the nonnegative bulk term can be discarded, and
the flux controls the difference of the two outgoing derivatives
on the closed fibre used by the scalar transport estimate. -/
theorem rr64B1_scalarFluxFromEnergy {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    {φ Φ : ℝ × ℝ → ℝ} :
    let a := (cEps c eps)^2
    let b := 1-a
    let m := 1/(2*b)
    let β := 2-alphaEps c eps
    let K := (curveCoeffEps c Λ eps)^b
    let t := uEps eps
    let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps t}
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let E := F '' S
    let VC := fun u => -(K*|u|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let Q := fun p : ℝ × ℝ =>
      {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
    let g := partialV E (φ-Φ)
    UniqueDiffOn ℝ E → DifferentiableOn ℝ φ E → DifferentiableOn ℝ Φ E →
    (∀ p ∈ E, ((∫ V in VC p.1..p.2, (g (p.1,V))^2) +
      (∫ z in Q p, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume))) ≤
        (1/2)*|p.1|^(RiiEps.energyOne m)) →
    ∀ p ∈ E,
      (∫ V in negativePowerChart b (vCurveEps c Λ eps p.1)..p.2,
        (partialV E φ (p.1,V)-partialV E Φ (p.1,V))^2) ≤
        |p.1|^(RiiEps.energyOne m) := by
  intro a b m β K t S F E VC uC Q g hE hφ hΦ hEnergy p hp
  have hDom : E = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha (uEps_neg he)
  have hp' := hp
  rw [hDom] at hp'
  have hV : negativePowerChart b (vCurveEps c Λ eps p.1) = VC p.1 :=
    firstStripPower_matchingCurve hΛ hd p.1
  have hLe : VC p.1 ≤ p.2 := hp'.2.2.1
  rw [hV]
  have hEq : (∫ V in VC p.1..p.2, (g (p.1,V))^2) =
      ∫ V in VC p.1..p.2, (partialV E φ (p.1,V)-partialV E Φ (p.1,V))^2 := by
    apply intervalIntegral.integral_congr
    intro V hV
    rw [uIcc_of_le hLe] at hV
    have hv : (p.1,V) ∈ E := by
      rw [hDom]
      exact ⟨hp'.1,hp'.2.1,hV.1,hV.2.trans hp'.2.2.2⟩
    change (partialV E (fun q => φ q-Φ q) (p.1,V))^2 = _
    rw [DoubleNull.partialV_sub (hE _ hv) (hφ _ hv) (hΦ _ hv)]
  rw [← hEq]
  have hBulk : 0 ≤ ∫ z in Q p, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume) :=
    integral_nonneg fun z => mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sq_nonneg _)
  exact ((le_add_of_nonneg_right hBulk).trans (hEnergy p hp)).trans
    (mul_le_of_le_one_left (by positivity) (by norm_num))

end CriticalCollapse.RrChainB
