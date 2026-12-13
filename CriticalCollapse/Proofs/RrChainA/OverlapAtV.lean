module

public import CriticalCollapse.Proofs.RrChainA.OverlapPowers
public import CriticalCollapse.Proofs.RrChainA.ConeChartWeights

@[expose] public section
namespace CriticalCollapse.RrChainA
open GammaCe

/-- Graph node RR-65-1 (P63-65-RERUNS L410–415): the two actual
Region I comparisons, after the source outgoing chart change, control the
full weight sum. This is a pointwise analytic adapter, not a node export. -/
theorem rr651_overlapAtV {n : ℕ} (hn : 1 ≤ n) {c U V K C rv g R : ℝ}
    (hc : c^2 = (2*(n : ℝ)-1)/(2*n)) (hc1 : c^2 ≤ 1)
    (hV : V < 0) (hU : 0 < U) (hU1 : U ≤ 1) (hK : 0 < K)
    (hC : 1 ≤ C) (hg : 0 < g)
    (hcurve : K*U^(c^2+2) ≤ |inverseOutgoingChart n V|)
    (hGlo : C⁻¹*(U/|inverseOutgoingChart n V|)^(c^2) ≤ g)
    (hGhi : g ≤ C*(U/|inverseOutgoingChart n V|)^(c^2))
    (hrlo : 1/4 ≤ rv) (hrhi : rv ≤ 3/4)
    (hR : R = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*rv) :
    let F := 1+K^(-c^2)
    let A := 4*(1+C)*(1+F)*(1+2*(n : ℝ))
    1 ≤ A ∧
      (A⁻¹*(U^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤ 2*U^(c^2)/g ∧
        2*U^(c^2)/g ≤ 2*A*(U^(c^2+2)+|V|^(2*(n : ℝ)-1))) ∧
      (A⁻¹*(U^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤ R ∧
        R ≤ A*(U^(c^2+2)+|V|^(2*(n : ℝ)-1))) := by
  intro F A
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : inverseOutgoingChart n V < 0 := by
    dsimp [inverseOutgoingChart]
    exact neg_neg_of_pos (pow_pos (neg_pos.mpr hV) _)
  have hY : 0 < |inverseOutgoingChart n V| := abs_pos.mpr hv.ne
  have heY : |inverseOutgoingChart n V|^(c^2) = |V|^(2*(n : ℝ)-1) := by
    have H := (RiiOwnerB.canonical_chart_weight hn hc hV).1
    simpa only [inverseOutgoingChart,abs_of_neg hV] using H
  have hN := rr651_overlapNormalized hU hY (by linarith only [hC] : 0 < C) hg hGlo hGhi
  rw [heY] at hN
  have hPow := rr651_overlapPower hU hU1 hY.le hK (sq_nonneg c) hc1 hcurve
  rw [heY] at hPow
  have hTY : U^(c^2+2) ≤ (F-1)*|V|^(2*(n : ℝ)-1) := by
    simpa only [F,add_sub_cancel_left] using hPow
  have hW : 0 ≤ |V|^(2*(n : ℝ)-1) := Real.rpow_nonneg (abs_nonneg V) _
  have hRlo : |V|^(2*(n : ℝ)-1)/4 ≤ R := by
    rw [hR]
    have H := mul_le_mul_of_nonneg_left hrlo (show 0 ≤ 2*(n : ℝ)*|V|^(2*(n : ℝ)-1) by positivity)
    have H' := mul_nonneg (show 0 ≤ 2*(n : ℝ)-1 by linarith only [hnR]) hW
    nlinarith only [H,H']
  have hRhi : R ≤ (2*(n : ℝ))*|V|^(2*(n : ℝ)-1) := by
    rw [hR]
    have H := mul_le_mul_of_nonneg_left (hrhi.trans (by norm_num : (3/4 : ℝ) ≤ 1))
      (show 0 ≤ 2*(n : ℝ)*|V|^(2*(n : ℝ)-1) by positivity)
    simpa only [mul_one] using H
  have hF : 1 ≤ F := by
    dsimp only [F]
    linarith only [Real.rpow_nonneg hK.le (-c^2)]
  have H := rr651_overlapComparisons hC hF
    (show 1 ≤ 2*(n : ℝ) by linarith only [hnR]) hW (by positivity : 0 ≤ U^(c^2+2))
    hTY hN.1 hN.2 hRlo hRhi
  simpa only [mul_div_assoc] using H

end CriticalCollapse.RrChainA
