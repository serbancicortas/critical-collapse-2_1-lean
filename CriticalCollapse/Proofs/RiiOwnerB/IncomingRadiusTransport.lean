module

public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport
public import CriticalCollapse.Proofs.RiiOwnerB.RadiusSecond

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1791): differentiating the actual radius wave equation yields the
incoming second-radius transport identity. All three derivatives are taken
within the source carrier and commute only at interior-accumulation points. -/
theorem incomingRadius_second_transport {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {O R Φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D O R Φ)
    (hpi : ∀ p ∈ D, p ∈ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialU D (partialU D R)) p =
      (Λ/2)*O p*(partialU D (fun q => Real.log (O q)) p*R p+partialU D R p) := by
  have hR := hsol.2.2.2.1
  have hRU : ContDiffOn ℝ 2 (partialU D R) D := contDiffOn_partialU hR hsol.2.1
  have heq : EqOn (partialV D (partialU D R)) (fun q => (Λ/2)*(O q*R q)) D := by
    intro q hq
    rw [← partialU_partialV_comm (hR.of_le (by norm_num)) hsol.2.1 hq (hpi q hq)]
    have H := (hsol.2.2.2.2.2.2 q hq).2.1
    nlinarith only [H]
  rw [← partialU_partialV_comm hRU hsol.2.1 hp (hpi p hp),partialU_congr heq hp]
  have hO := (hsol.2.2.1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hR' := (hR.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hprod := (hO.mul hR').const_mul (Λ/2)
  change HasFDerivWithinAt (fun q => (Λ/2)*(O q*R q)) _ D p at hprod
  have hlog := hO.log (hsol.2.2.2.2.2.1 p hp).ne'
  rw [partialU_eq_of_hasFDerivWithinAt hprod (hsol.2.1 p hp),
    partialU_eq_of_hasFDerivWithinAt hlog (hsol.2.1 p hp)]
  simp only [smul_apply,add_apply,smul_eq_mul]
  dsimp only [partialU]
  field_simp [(hsol.2.2.2.2.2.1 p hp).ne']
  ring

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1791): the within-domain incoming second derivative has its literal
vertical transport formula, including the actual source curve endpoint. -/
theorem incomingRadius_second_integral {Λ u b V : ℝ} {D : Set (ℝ × ℝ)}
    {O R Φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D O R Φ)
    (hpi : ∀ p ∈ D, p ∈ closure (interior D)) (hbV : b ≤ V)
    (hseg : ∀ W ∈ Icc b V, (u,W) ∈ D) :
    partialU D (partialU D R) (u,V) = partialU D (partialU D R) (u,b)+
      ∫ W in b..V, (Λ/2)*O (u,W)*
        (partialU D (fun q => Real.log (O q)) (u,W)*R (u,W)+partialU D R (u,W)) := by
  have hRR : ContDiffOn ℝ 1 (partialU D (partialU D R)) D :=
    contDiffOn_partialU (contDiffOn_partialU hsol.2.2.2.1 hsol.2.1) hsol.2.1
  rw [partialV_integral hsol.2.1 hRR hbV hseg]
  congr 1
  apply intervalIntegral.integral_congr
  intro W hW
  rw [uIcc_of_le hbV] at hW
  exact incomingRadius_second_transport hsol hpi (hseg W hW)

end CriticalCollapse.RiiOwnerB
