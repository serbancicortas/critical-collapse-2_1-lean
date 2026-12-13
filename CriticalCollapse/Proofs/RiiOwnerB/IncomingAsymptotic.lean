module

public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(d)): the two radius
comparisons convert the preliminary radius error into the needed weighted
square-root error. -/
theorem radius_sqrt_difference {X Ra Rb q C : ℝ} (hX : 0 < X)
    (ha : X/4 ≤ Ra) (hb : X/4 ≤ Rb) (_hC : 0 ≤ C)
    (he : |Ra-Rb| ≤ 2*C*X^(q+2)) :
    |Real.sqrt Ra-Real.sqrt Rb| ≤ 2*C*X^(q+3/2) := by
  have ha0 : 0 < Ra := (by positivity : 0 < X/4).trans_le ha
  have hb0 : 0 < Rb := (by positivity : 0 < X/4).trans_le hb
  have hsa := Real.sqrt_le_sqrt ha
  have hsb := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_div hX.le,show Real.sqrt (4:ℝ) = 2 by norm_num] at hsa hsb
  have hsum : Real.sqrt X ≤ Real.sqrt Ra + Real.sqrt Rb := by linarith
  have hid : (Real.sqrt Ra-Real.sqrt Rb)*(Real.sqrt Ra+Real.sqrt Rb) = Ra-Rb := by
    nlinarith only [Real.sq_sqrt ha0.le,Real.sq_sqrt hb0.le]
  have habs := congrArg abs hid
  rw [abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
  have H : |Real.sqrt Ra-Real.sqrt Rb| * Real.sqrt X ≤ 2*C*X^(q+2) := by
    exact ((mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq habs).trans he
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hX)).2 at H
  apply H.trans_eq
  rw [div_eq_mul_inv,Real.sqrt_eq_rpow,← Real.rpow_neg hX.le]
  calc
    _ = 2*C*(X^(q+2)*X^(-(1/2):ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hX]; congr 2; ring

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(c)): finite slice energy
of order X^beta and a curve length of the same order give the precise
weighted incoming oscillation power. -/
theorem incoming_energy_power {X β K E d Z : ℝ} (hX : 0 < X)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hd : d ≤ K*X^β)
    (hZ : |Z| ≤ X^(-(1/2):ℝ)*Real.sqrt d*Real.sqrt (E*X^β)) :
    |Z| ≤ Real.sqrt K*Real.sqrt E*X^(β-1/2) := by
  apply hZ.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd)
    (by positivity : 0 ≤ X^(-(1/2):ℝ))) (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_mul hK,Real.sqrt_mul hE]
  have hs : Real.sqrt (X^β) = X^(β/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hX.le]
    congr 1
    ring
  rw [hs]
  calc
    _ = Real.sqrt K*Real.sqrt E*(X^(-(1/2):ℝ)*X^(β/2)*X^(β/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hX,← Real.rpow_add hX]; congr 2; ring

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(c)–(e)): weighted incoming
oscillation, the source curve trace and the preliminary radius comparison
imply the literal incoming scalar leading asymptotic, with one coefficient. -/
theorem incoming_asymptotic_from_weighted {X Ra Rb q β c ua ub S T C : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hq : 0 ≤ q) (hβ : β ≤ 1) (hc : |c| ≤ 1)
    (ha : X/4 ≤ Ra) (hb : X/4 ≤ Rb) (haX : Ra ≤ X)
    (_hS : 0 ≤ S) (_hT : 0 ≤ T) (hC : 0 ≤ C)
    (hrad : |Ra-Rb| ≤ 2*C*X^(q+2))
    (htrace : |ua-c/X| ≤ T*X^(β-1))
    (hosc : |Real.sqrt Rb*ub-Real.sqrt Ra*ua| ≤ S*X^(β-1/2)) :
    |ub-c/X| ≤ 2*(S+T+2*C)*X^(β-1) := by
  have ha0 : 0 < Ra := (by positivity : 0 < X/4).trans_le ha
  have hb0 : 0 < Rb := (by positivity : 0 < X/4).trans_le hb
  have htrace' : |Real.sqrt Ra*(ua-c/X)| ≤ T*X^(β-1/2) := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (mul_le_mul (Real.sqrt_le_sqrt haX) htrace (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    rw [Real.sqrt_eq_rpow]
    calc
      _ = T*(X^(1/2:ℝ)*X^(β-1)) := by ring
      _ = _ := by rw [← Real.rpow_add hX]; congr 2; ring
  have hlast : |(Real.sqrt Ra-Real.sqrt Rb)*(c/X)| ≤ 2*C*X^(β-1/2) := by
    have hcX : |c/X| ≤ X^(-1:ℝ) := by
      rw [abs_div,abs_of_pos hX,Real.rpow_neg_one]
      exact (div_le_div_of_nonneg_right hc hX.le).trans_eq (one_div X)
    rw [abs_mul]
    apply (mul_le_mul (radius_sqrt_difference hX ha hb hC hrad) hcX (abs_nonneg _) (by positivity)).trans
    have hp : X^(q+1/2) ≤ X^(β-1/2) := Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith)
    calc
      _ = 2*C*(X^(q+3/2)*X^(-1:ℝ)) := by ring
      _ = 2*C*X^(q+1/2) := by rw [← Real.rpow_add hX]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hw : |Real.sqrt Rb*(ub-c/X)| ≤ (S+T+2*C)*X^(β-1/2) := by
    have he : Real.sqrt Rb*(ub-c/X) =
        (Real.sqrt Rb*ub-Real.sqrt Ra*ua) + Real.sqrt Ra*(ua-c/X) +
          (Real.sqrt Ra-Real.sqrt Rb)*(c/X) := by ring
    rw [he]
    exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
      ((add_le_add (add_le_add hosc htrace') hlast).trans_eq (by ring))
  have hi : (Real.sqrt Rb)⁻¹ ≤ 2*X^(-(1/2):ℝ) := by
    have H := inverse_sqrt_radius_le hX hb
    have he : (Real.sqrt Rb)⁻¹ = 2*(1/(2*Real.sqrt Rb)) := by ring
    rw [he]
    linarith only [H]
  calc
    _ = (Real.sqrt Rb)⁻¹ * |Real.sqrt Rb*(ub-c/X)| := by
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hb0).ne',one_mul]
    _ ≤ (2*X^(-(1/2):ℝ))*((S+T+2*C)*X^(β-1/2)) :=
      mul_le_mul hi hw (abs_nonneg _) (by positivity)
    _ = _ := by
      calc
        _ = 2*(S+T+2*C)*(X^(-(1/2):ℝ)*X^(β-1/2)) := by ring
        _ = _ := by rw [← Real.rpow_add hX]; congr 2; ring

end CriticalCollapse.RiiOwnerB
