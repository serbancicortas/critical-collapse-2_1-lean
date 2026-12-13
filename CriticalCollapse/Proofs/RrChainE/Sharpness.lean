module

public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RrChainB

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM (3.2), §3.3): restore
the exact second-derivative anomaly from the renormalized derivative.
This is within-domain calculus on either smooth side of the seam. -/
theorem rrF1FA_secondIdentity {S : Set ℝ} {H f : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hH : ContDiffOn ℝ 1 H S) (hf : ContDiffOn ℝ 2 f S)
    {V : ℝ} (hV : V ∈ S) :
    derivWithin (derivWithin f S) S V =
      Real.exp (2*H V) * hatDerivative H S (hatDerivative H S f) V +
        derivWithin H S V * derivWithin f S V := by
  rw [rrF1ChDef_second hS hH hf hV]
  have he : Real.exp (2*H V) * Real.exp (-2*H V) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [← mul_assoc, he]
  ring

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM §3.3, lower bound):
a positive anomaly dominates a smaller renormalized remainder. The scalar
case uses sqrt(r) times each jet; the radius case uses the unweighted jets. -/
theorem rrF1FA_anomalyDominates {jet good h1 first k b eps W : ℝ}
    (hk : 0 ≤ k) (hb : 0 ≤ b) (he : 0 ≤ eps) (hW : 0 ≤ W)
    (hjet : jet = good + h1*first) (hh : k*eps ≤ h1)
    (hfirst : b*W ≤ first) (hgood : |good| ≤ (k*b/2)*eps*W) :
    (k*b/2)*eps*W ≤ jet := by
  have hprod : (k*eps)*(b*W) ≤ h1*first :=
    mul_le_mul hh hfirst (mul_nonneg hb hW) ((mul_nonneg hk he).trans hh)
  have hg := (abs_le.mp hgood).1
  nlinarith only [hjet, hprod, hg]

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM §3.3, ratio): under the
source interior scale U^q<=delta*epsilon the ratio is at least k/(2 delta).
This helper explicitly retains the scale condition; domain admissibility
and the exponential corner cutoff remain separate obligations. -/
theorem rrF1FA_ratio {U q h eps delta k jet : ℝ}
    (hU : 0 < U) (hd : 0 < delta) (hk : 0 ≤ k)
    (hscale : U^q ≤ delta*eps) (hlow : (k/2)*eps*U^h ≤ jet) :
    k/(2*delta) ≤ jet / U^(h+q) := by
  have hq : 0 < U^q := Real.rpow_pos_of_pos hU _
  have hh : 0 < U^h := Real.rpow_pos_of_pos hU _
  rw [Real.rpow_add hU, le_div_iff₀ (mul_pos hh hq)]
  have h1 : k/(2*delta) * U^q ≤ (k/2)*eps := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*delta)]
    nlinarith [mul_le_mul_of_nonneg_left hscale hk]
  have h2 := mul_le_mul_of_nonneg_left h1 hh.le
  nlinarith only [h2, hlow]

end CriticalCollapse.RrChainE
