module

public import CriticalCollapse.Proofs.RiiOwnerB.PowerIntegrals

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set MeasureTheory

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1772–1781): the complete two-monomial lapse source bound integrates
with its actual moving endpoint. The curve trace and bulk term share one
coefficient independent of the evaluation point. -/
theorem outgoing_lapse_integral_bound {u a Y q N T G H HC : ℝ} {g : ℝ → ℝ}
    (hua : u ≤ a) (ha : a < 0) (hq : 0 ≤ q) (hY : 0 ≤ Y)
    (hT : 0 ≤ T) (hG : 0 ≤ G)
    (htransport : H = HC+∫ t in a..u, g t)
    (htrace : |HC| ≤ T*Y^(N-1)*|a|^(-(1/2):ℝ))
    (hbound : ∀ t ∈ Icc u a, |g t| ≤ G*((-t)^q+Y^(N-1)*(-t)^(-(3/2):ℝ))) :
    |H|+|HC| ≤ (2*T+2*G)*(|u|^(q+1)+Y^(N-1)*|a|^(-(1/2):ℝ)) := by
  have hi (s : ℝ) : IntervalIntegrable (fun t : ℝ => (-t)^s) volume u a :=
    (continuous_neg.continuousOn.rpow_const
      (fun t (ht : t ∈ Icc u a) => Or.inl (by linarith [ht.2]))).intervalIntegrable_of_Icc hua
  have i₁ := hi q
  have i₂ := (hi (-(3/2):ℝ)).const_mul (Y^(N-1))
  have HM := intervalIntegral.norm_integral_le_of_norm_le (f := g) hua
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le,ht.2⟩)) ((i₁.add i₂).const_mul G)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add i₁ i₂,
    intervalIntegral.integral_const_mul,Real.norm_eq_abs] at HM
  have H₁ := (power_segment_upper (s := q) hua ha (by linarith)).trans
    (div_le_self (by positivity) (by linarith))
  have H₂ := integral_neg_three_halves_le hua ha
  have Hint : |∫ t in a..u, g t| ≤
      G*(|u|^(q+1)+2*Y^(N-1)*|a|^(-(1/2):ℝ)) := by
    rw [intervalIntegral.integral_symm,abs_neg]
    apply HM.trans
    apply mul_le_mul_of_nonneg_left _ hG
    have H₂' := mul_le_mul_of_nonneg_left H₂ (by positivity : 0 ≤ Y^(N-1))
    nlinarith only [H₁,H₂']
  have Htri : |H| ≤ |HC|+|∫ t in a..u, g t| := by rw [htransport]; exact abs_add_le _ _
  have hP : 0 ≤ |u|^(q+1) := by positivity
  have hQ : 0 ≤ Y^(N-1)*|a|^(-(1/2):ℝ) := by positivity
  nlinarith only [Htri,Hint,htrace,mul_nonneg hT hP,mul_nonneg hG hP]

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1773): the frozen scalar and lapse comparisons imply the exact
integrable two-monomial majorant of the mixed logarithmic lapse source. -/
theorem outgoing_lapse_pointwise_majorant {X Y q N Λ O pu pv C A B : ℝ}
    (hX : 0 < X) (hY : 0 ≤ Y) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hO : |O| ≤ C*X^q) (hpu : |pu| ≤ A*X^(-1:ℝ))
    (hpv : |pv| ≤ B*(Y^(N-1)*X^(-(1/2):ℝ)+X^(q+1))) :
    |Λ/2*O-pu*pv| ≤ (|Λ|/2*C+A*B)*(X^q+Y^(N-1)*X^(-(3/2):ℝ)) := by
  have H : |Λ/2*O-pu*pv| ≤ |Λ|/2*(C*X^q)+(A*X^(-1:ℝ))*(B*(Y^(N-1)*X^(-(1/2):ℝ)+X^(q+1))) :=
    (abs_sub (Λ/2*O) (pu*pv)).trans (add_le_add
    (by rw [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)];
        exact mul_le_mul_of_nonneg_left hO (by positivity))
    (by rw [abs_mul]; exact mul_le_mul hpu hpv (abs_nonneg _) (by positivity)))
  have he : (A*X^(-1:ℝ))*(B*(Y^(N-1)*X^(-(1/2):ℝ)+X^(q+1))) =
      A*B*(Y^(N-1)*X^(-(3/2):ℝ)+X^q) := by
    rw [mul_add]
    have h₁ : X^(-1:ℝ)*X^(-(1/2):ℝ) = X^(-(3/2):ℝ) := by
      rw [← Real.rpow_add hX]; norm_num
    have h₂ : X^(-1:ℝ)*X^(q+1) = X^q := by rw [← Real.rpow_add hX]; congr 1; ring
    calc
      _ = A*B*(Y^(N-1)*(X^(-1:ℝ)*X^(-(1/2):ℝ)))+A*B*(X^(-1:ℝ)*X^(q+1)) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  rw [he] at H
  have Hextra : 0 ≤ |Λ|/2*C*(Y^(N-1)*X^(-(3/2):ℝ)) := by positivity
  nlinarith only [H,Hextra]

end CriticalCollapse.RiiOwnerB.AuditFix
