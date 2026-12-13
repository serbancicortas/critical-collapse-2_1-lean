module

public import CriticalCollapse.Proofs.GarfEight.Weights

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact

/-- Graph node GARF-EIGHT (GARF-CLOSE L306-L320): the auxiliary u lapse estimate
with the same c² coefficient and the frozen within-domain derivative. -/
theorem garfEight_lapseU (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    |partialU D0 (fun q => Real.log (lapse c q)) p| ≤ c^2*|p.1|^(-1:ℝ) := by
  obtain ⟨ha, hb, hau, hbv⟩ := garfExact_roots hp
  have hs := add_pos ha hb
  have hba : b p ≤ a p := by have := hp.1; nlinarith
  have hc : (a p-b p)/(a p+b p) ≤ 1 := (div_le_iff₀ hs).2 (by linarith)
  have h : |logU c p| *(a p)^2 ≤ c^2 := by
    convert mul_le_mul_of_nonneg_left hc (sq_nonneg c) using 1 <;>
      (try simp only [logU, abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos ha,
        abs_of_pos hs, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (sub_nonneg.2 hba)]) <;>
      field_simp [ha.ne', hs.ne']
  have he : (fun q => Real.log (lapse c q)) = logLapse c := by
    funext q
    simp [lapse]
  rw [he, ((garfExact_log_jet c hp).partials hp).1, Real.rpow_neg_one,
    abs_of_neg (lt_of_le_of_lt hp.1 hp.2), ← hau]
  simpa only [div_eq_mul_inv] using (le_div_iff₀ (sq_pos_of_pos ha)).2 h

/-- Graph node GARF-EIGHT (GARF-CLOSE L359-L374): the auxiliary third v lapse
bound, with coefficient 2c², for the actual iterated within-domain derivative. -/
theorem garfEight_lapseThird (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    |partialV D0 (partialV D0 (partialV D0 (fun q => Real.log (lapse c q)))) p| ≤
      (2*c^2)*|p.2|^(-3:ℝ) := by
  obtain ⟨ha, hb, hau, hbv⟩ := garfExact_roots hp
  have hs := add_pos ha hb
  have hba : b p ≤ a p := by have := hp.1; nlinarith
  have hcube : (b p)^3 ≤ (a p)^3 := pow_le_pow_left₀ hb.le hba 3
  have hnum : 0 ≤ 4*(a p)^3+9*(a p)^2*b p+3*a p*(b p)^2-4*(b p)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (a p)) hb.le,
      mul_nonneg ha.le (sq_nonneg (b p))]
  have hcap :
      (4*(a p)^3+9*(a p)^2*b p+3*a p*(b p)^2-4*(b p)^3)/
        (2*(a p+b p)^3) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg (a p)) hb.le,
      mul_nonneg ha.le (sq_nonneg (b p)), pow_nonneg hb.le 3]
  have h : |logVVV c p| *(b p)^6 ≤ 2*c^2 := by
    convert mul_le_mul_of_nonneg_left hcap (sq_nonneg c) using 1 <;>
      (try simp only [logVVV, abs_div, abs_mul, abs_pow, abs_of_pos hb, abs_of_pos hs,
        abs_of_nonneg (sq_nonneg c), abs_of_nonneg hnum,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]) <;>
      field_simp [hb.ne', hs.ne']
  have hw : |p.2|^(-3:ℝ) = ((b p)^6)⁻¹ := by
    convert garfEight_halfPower p.2 hp.2.le 6 using 1 <;> norm_num [b]
  have he : (fun q => Real.log (lapse c q)) = logLapse c := by
    funext q
    simp [lapse]
  rw [he, (garfExact_lapse_third c hp).2, hw]
  simpa only [div_eq_mul_inv] using
    (le_div_iff₀ (show 0 < (b p)^6 by positivity)).2 h

end CriticalCollapse.GarfEight
