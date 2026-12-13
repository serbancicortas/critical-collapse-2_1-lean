module

public import CriticalCollapse.Proofs.EpsChainB.RealIncomingRadiusBound
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B1 (B1-uu), RR64B-CLOSE section 4.5: on the literal source
V^epsilon image, the actual primitive solution and first-order/curve
numerical inputs imply the incoming second-radius estimate with one
positive constant chosen before epsilon, both cone endpoints and the
fields. The real-parameter curve coefficient, actual image geometry and
radius transport are proved internally. This component does not assume
or assert the complete RR-64-B1 existence/energy/pointwise conclusion. -/
theorem firstStripPower_incomingRadius_uniform
    (c Λ C L M T : ℝ) (hΛ : Λ < 0)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ eps : ℝ,
      let a := (cEps c eps)^2
      3/4 ≤ a → a < 1 → ∀ uIn uE : ℝ,
      -1 ≤ uIn → uIn < uE → uE < 0 → ∀ O R Φ : ℝ × ℝ → ℝ,
      let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart (1-a) q.2)) ''
        {q : ℝ × ℝ | q ∈ regionIIEps uIn uE c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps uE}
      IsDoubleNullSolution 2 Λ E O R Φ →
      (∀ q ∈ E, |O q| ≤ C*|q.1|^a ∧ |R q| ≤ |q.1| ∧
        |partialU E R q| ≤ M ∧
        |partialU E (fun z => Real.log (O z)) q| ≤ L*|q.1|^(-1:ℝ)) →
      (∀ u ∈ Icc uIn uE,
        |partialU E (partialU E R)
          (u,negativePowerChart (1-a) (vCurveEps c Λ eps u))| ≤ T*|u|) →
      ∀ q ∈ E, |partialU E (partialU E R) q| ≤ B*|q.1| := by
  let G := |Λ|/2*C*(L+M)
  let Kmax := max 1 (|Λ|^2)
  let B := T+G*Kmax+1
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hKm : 0 ≤ Kmax := le_trans (by norm_num) (le_max_left _ _)
  have hB : 0 < B := by dsimp [B]; nlinarith [mul_nonneg hG hKm]
  refine ⟨B,hB,?_⟩
  intro eps a ha ha1 uIn uE huIn hu huE O R Φ E hsol hrows htrace
  have hc : cEps c eps ≠ 0 := by
    intro hh
    have : 3/4 ≤ (0:ℝ) := by simpa only [a,hh,zero_pow (by norm_num : 2 ≠ 0)] using ha
    norm_num at this
  let K := (curveCoeffEps c Λ eps)^(1-a)
  obtain ⟨hK,hKbound⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
  have he : E = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
      -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))} :=
    firstStripPower_eq_realFirstStrip hΛ hc ha1 huE
  rw [he] at hsol hrows htrace ⊢
  simp only [a,firstStripPower_matchingCurve hΛ hc] at htrace
  have hh := realFirstStrip_incomingRadius_bound ha ha1 huIn hu huE hK hC hL hM hsol
    (fun q hq => (hrows q hq).1) (fun q hq => (hrows q hq).2.1)
    (fun q hq => (hrows q hq).2.2.1) (fun q hq => (hrows q hq).2.2.2) htrace
  intro q hq
  apply (hh q hq).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hGK := mul_le_mul_of_nonneg_left hKbound hG
  change T+G*K ≤ B
  dsimp [B]
  linarith only [hGK]

end CriticalCollapse.EpsChainB
