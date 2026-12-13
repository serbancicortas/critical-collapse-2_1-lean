module

public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- IIF-GAM loss conversion (II-F-CLOSE section 5, remark i): a
width upper bound transfers a negative u power to a negative V power.
The coefficient depends only on the width coefficient and exponents. -/
theorem iifGam_u_loss_to_v {U V B beta eta q : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V) (hB : 0 ≤ B)
    (he : 0 ≤ eta) (hq : q ≤ beta*eta) (hWidth : V ≤ B*U^beta) :
    U^(-q) ≤ B^eta*V^(-eta) := by
  rw [Real.rpow_neg hV.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hV eta)).2
  calc
    U^(-q)*V^eta ≤ U^(-q)*(B*U^beta)^eta := by gcongr
    _ = B^eta*U^(beta*eta-q) := by
      rw [Real.mul_rpow hB (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le]
      calc
        U^(-q)*(B^eta*U^(beta*eta)) = B^eta*(U^(-q)*U^(beta*eta)) := by ring
        _ = B^eta*U^(beta*eta-q) := by
          rw [← Real.rpow_add hU]
          congr 2 <;> ring
    _ ≤ B^eta*1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hU.le hU1 (by linarith)) (by positivity)
    _ = B^eta := mul_one _

/-- IIF-GAM logarithm estimate (II-F-CLOSE section 5, remark ii):
the square of the full logarithmic V weight costs eta/2, rather than
eta on each factor. -/
theorem iifGam_log_square {V eta : ℝ} (hV : 0 < V) (hV1 : V ≤ 1)
    (he : 0 < eta) (he4 : eta ≤ 4) :
    (1+Real.log (1/V))^2 ≤ (eta/4)⁻¹^2*V^(-eta/2) := by
  have ht : 0 < eta/4 := by positivity
  have ht1 : eta/4 ≤ 1 := by linarith
  have hh := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hV) ht ht1
  have hInv : (1/V)^(eta/4) = V^(-(eta/4)) := by
    rw [one_div,Real.inv_rpow hV.le,Real.rpow_neg hV.le]
  rw [hInv] at hh
  have hlog : 0 ≤ 1+Real.log (1/V) := by
    have := Real.log_nonneg ((one_le_div hV).2 hV1)
    linarith
  have hs := mul_self_le_mul_self hlog hh
  have heq : (V^(-(eta/4)))^2 = V^(-eta/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hV.le]
    congr 1
    norm_num
    ring
  nlinarith only [hs,heq]

/-- IIF-GAM separated loss estimates (II-F-CLOSE section 5): the
pure u profile incurs only a u loss; the V profile incurs only a V loss.
Both constants are chosen before the point. This analytic statement
retains the actual logarithmic weights and the width bound. -/
theorem iifGam_separate_losses {theta eta beta B : ℝ}
    (ht : 0 < theta) (ht1 : 4*theta ≤ 1) (he : 0 < eta) (he4 : eta ≤ 4)
    (hB : 0 ≤ B) (hte : 4*theta ≤ eta) (hwidthExp : 4*theta ≤ beta*(eta/2)) :
    ∃ Cu > 0, ∃ Cv > 0, ∀ U V : ℝ,
      0 < U → U ≤ 1 → 0 < V → V ≤ 1 → V ≤ B*U^beta →
      (1+Real.log (1/U))+U^(-4*theta) ≤ Cu*U^(-eta) ∧
      (1+Real.log (1/U))+U^(-4*theta)+(1+Real.log (1/V))^2 ≤ Cv*V^(-eta) := by
  let Cu := (4*theta)⁻¹+1
  let Cv := Cu*B^(eta/2)+(eta/4)⁻¹^2+1
  have hCu : 0 < Cu := by dsimp [Cu]; positivity
  have hCv : 0 < Cv := by dsimp [Cv]; positivity
  refine ⟨Cu,hCu,Cv,hCv,?_⟩
  intro U V hU hU1 hV hV1 hWidth
  have hlog := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hU)
    (by positivity : 0 < 4*theta) ht1
  have hInv : (1/U)^(4*theta) = U^(-4*theta) := by
    rw [one_div,Real.inv_rpow hU.le,← Real.rpow_neg hU.le]
    congr 1 <;> ring
  rw [hInv] at hlog
  have hsum : (1+Real.log (1/U))+U^(-4*theta) ≤ Cu*U^(-4*theta) := by
    dsimp [Cu]
    linarith only [hlog]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith : -eta ≤ -4*theta)
  have hvpow : U^(-4*theta) ≤ B^(eta/2)*V^(-eta/2) := by
    simpa only [neg_mul,neg_div] using
      iifGam_u_loss_to_v hU hU1 hV hB (by positivity : 0 ≤ eta/2) hwidthExp hWidth
  have hlogv := iifGam_log_square hV hV1 he he4
  have hVpow := Real.rpow_le_rpow_of_exponent_ge hV hV1 (by linarith : -eta ≤ -eta/2)
  constructor
  · exact hsum.trans (mul_le_mul_of_nonneg_left hpow hCu.le)
  · have h1 := mul_le_mul_of_nonneg_left hvpow hCu.le
    have h2 := mul_le_mul_of_nonneg_left hVpow (by positivity : 0 ≤ Cu*B^(eta/2))
    have h3 := mul_le_mul_of_nonneg_left hVpow (by positivity : 0 ≤ (eta/4)⁻¹^2)
    have h4 : 0 ≤ V^(-eta) := by positivity
    dsimp only [Cv]
    nlinarith only [hsum,h1,h2,hlogv,h3,h4]

end CriticalCollapse.MiscBGB
