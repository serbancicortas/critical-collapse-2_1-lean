module

public import CriticalCollapse.Proofs.Prio12.FirstStripWave
public import CriticalCollapse.Proofs.Duphia302.Regularity
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section

namespace CriticalCollapse.Prio12
open Set NCData Elem EpsChainB

/-- Supporting step for RR-64-B1 (RR-64-B §3.0 and RR64B-CLOSE §3.4).
The actual approximate scalar in the power image of the physical first
strip is C2. Its difference with the physical solution satisfies the
real-index difference equation there, with the derivative domains and
pulled-back coefficients explicit. -/
theorem strip2B_realFirstStripActualWave {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (huIn : uIn < 0)
    (hc : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    {Ω r φ : ℝ × ℝ → ℝ} {θC φC : ℝ → ℝ}
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve (cEps c eps) Λ uIn) 0))
    (hφ : ContDiffOn ℝ 2 φC (Ico uIn 0)) :
    let t := uEps eps
    let ce := cEps c eps
    let b := 1-ce^2
    let m := 1/(2*b)
    let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧
      q.2 ≤ vCurveEps c Λ eps t}
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' D
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let rW := r ∘ w
    let φW := φ ∘ w
    let Φ := phiA ce Λ θC φC ∘ w
    let ψ := fun q => φW q-Φ q
    let J : ℝ × ℝ → ℝ := fun q => 2*m*|q.2|^(2*m-1)
    let κ := m*(4 : ℝ)^(-2*ce^2)*|Λ| *(ce^2+2)⁻¹
    let C : ℝ × ℝ → ℝ := fun q => |q.1|⁻¹*J q+κ*|q.1|^(ce^2+1)
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2*partialU E (partialV E Φ) q-|q.1|⁻¹*partialV E Φ q+C q*partialU E Φ q
    IsDoubleNullSolution 3 Λ D Ω r φ → (∀ q ∈ D, 0 < r q) →
    ContDiffOn ℝ 2 Φ E ∧ ContDiffOn ℝ 2 ψ E ∧
    ∀ q ∈ E,
      2*partialU E (partialV E ψ) q-|q.1|⁻¹*partialV E ψ q+C q*partialU E ψ q =
        -Fa q-(partialU E rW q/rW q+|q.1|⁻¹)*partialV E φW q-
          (partialV E rW q/rW q-2*J q*dvRA ce Λ (w q)/|q.1|)*partialU E φW q := by
  intro t ce b m D E w rW φW Φ ψ J κ C Fa hSol hRad
  have hb : 0 < b := sub_pos.mpr ha
  have ht : t < 0 := uEps_neg he
  have hDneg (p : ℝ × ℝ) (hp : p ∈ D) : p.2 < 0 :=
    hp.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hc ht)
  have hEneg (q : ℝ × ℝ) (hq : q ∈ E) : q.1 < 0 ∧ q.2 < 0 := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact ⟨hp.1.2.1.trans_lt ht,neg_neg_of_pos
      (Real.rpow_pos_of_pos (neg_pos.mpr (hDneg p hp)) _)⟩
  have hwDom : MapsTo w E D := by
    rintro q ⟨p,hp,rfl⟩
    simpa only [w, negativePowerChart_inverse hb.ne' (hDneg p hp), Prod.eta] using hp
  have hwR : MapsTo w E (regionII ce Λ uIn) := fun q hq =>
    Eps290.regionIIEps_mem_regionII ht (hwDom hq).1 (hDneg _ (hwDom hq))
  have hwDiff : ContDiffOn ℝ 2 w E :=
    contDiffOn_fst.prodMk
      ((negativePowerChart_contDiffOn b⁻¹ 2).comp contDiffOn_snd
        (fun q hq => (hEneg q hq).2))
  have hΦ : ContDiffOn ℝ 2 Φ E :=
    (Duphia302.phiA_contDiffOn_two hc ha hΛ huIn θC φC hθ hφ).comp hwDiff hwR
  have hindex : 2*m*(1-ce^2) = 1 := by
    change 2*(1/(2*b))*b = 1
    field_simp
  have hinv : b⁻¹ = 2*m := by
    change b⁻¹ = 2*(1/(2*b))
    field_simp
  have hSolW := (firstStripPower_solution_iff hΛ he hc ha 3).2 hSol
  have hWave := strip2B_realFirstStripErrorWave hindex
    (Trans.isDoubleNullSolution_of_le hSolW (by norm_num) (by norm_num))
    hΦ hEneg (fun q hq => (hRad (w q) (hwDom hq)).ne')
  refine ⟨hΦ,hWave.1,?_⟩
  intro q hq
  have H := hWave.2 q hq
  have hwEq : w q = (q.1,negativePowerChart (2*m) q.2) := by dsimp only [w]; rw [hinv]
  simpa only [hwEq] using H

end CriticalCollapse.Prio12
