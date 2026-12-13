module

public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact

/-- Graph node GARF-EIGHT (GARF-CLOSE L270-L304): positive rational certificates
for the eight derivative ratios, expressed in the positive square roots a,b. -/
theorem garfEight_ratioBounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    a / (a+b) ≤ 1 ∧
    a^2 / (2*(a+b)^2) ≤ 1/2 ∧
    a*(a+2*b) / (2*(a+b)^2) ≤ 1/2 ∧
    a^2*(a+3*b) / (4*(a+b)^3) ≤ 1/4 ∧
    a*(3*a^2+9*a*b+8*b^2) / (4*(a+b)^3) ≤ 3/4 ∧
    0 ≤ (a-b)/(a+b) ∧ (a-b)/(a+b) ≤ 1 ∧
    0 ≤ (a^2+a*b-b^2)/(a+b)^2 ∧ (a^2+a*b-b^2)/(a+b)^2 ≤ 1 := by
  have hs : 0 < a+b := add_pos ha hb
  have h2 : 0 < 2*(a+b)^2 := by positivity
  have h4 : 0 < 4*(a+b)^3 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ hs).2 (by linarith)
  · apply (div_le_iff₀ h2).2
    nlinarith [mul_pos ha hb, sq_nonneg b]
  · apply (div_le_iff₀ h2).2
    nlinarith [sq_nonneg b]
  · apply (div_le_iff₀ h4).2
    nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ 3*a+b by positivity)]
  · apply (div_le_iff₀ h4).2
    nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ a+3*b by positivity)]
  · exact div_nonneg (sub_nonneg.2 hba) hs.le
  · exact (div_le_iff₀ hs).2 (by linarith)
  · apply div_nonneg _ (sq_nonneg _)
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 hba), sq_nonneg a]
  · apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    nlinarith [mul_pos ha hb, sq_nonneg b]

/-- Graph node GARF-EIGHT (GARF-CLOSE L148,L152): b≤a on the full domain D0. -/
theorem garfEight_rootOrder {p : ℝ × ℝ} (hp : p ∈ D0) : b p ≤ a p := by
  obtain ⟨ha, hb, hau, hbv⟩ := garfExact_roots hp
  have huv := hp.1
  nlinarith

/-- Graph node GARF-EIGHT (GARF-CLOSE L270-L304): all eight weighted rational
formula bounds; each positive weight is moved to the left, avoiding division by c. -/
theorem garfEight_formulaBounds (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    |phiU c p| * (a p)^2 ≤ |c| ∧
    |phiV c p| * (a p*b p) ≤ |c| ∧
    |phiUV c p| * ((a p)^3*b p) ≤ |c|/2 ∧
    |phiVV c p| * (a p*(b p)^3) ≤ |c|/2 ∧
    |phiUVV c p| * ((a p)^3*(b p)^3) ≤ |c|/4 ∧
    |phiVVV c p| * (a p*(b p)^5) ≤ 3*|c|/4 ∧
    |logV c p| * (b p)^2 ≤ c^2 ∧
    |logVV c p| * (b p)^4 ≤ c^2 := by
  obtain ⟨ha, hb, -, -⟩ := garfExact_roots hp
  have hs := add_pos ha hb
  have hba := garfEight_rootOrder hp
  obtain ⟨h1, h3, h4, h5, h6, h7pos, h7, h8pos, h8⟩ :=
    garfEight_ratioBounds ha hb hba
  have hnum8 : 0 ≤ (a p)^2+a p*b p-(b p)^2 := by
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 hba), sq_nonneg (a p)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert mul_le_mul_of_nonneg_left h1 (abs_nonneg c) using 1 <;>
      (try simp only [phiU, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hs]) <;>
      field_simp [ha.ne', hs.ne']
  · convert mul_le_mul_of_nonneg_left h1 (abs_nonneg c) using 1 <;>
      (try simp only [phiV, abs_div, abs_mul, abs_of_pos hb, abs_of_pos hs]) <;>
      field_simp [hb.ne', hs.ne']
  · convert mul_le_mul_of_nonneg_left h3 (abs_nonneg c) using 1 <;>
      (try simp only [phiUV, abs_div, abs_mul, abs_pow, abs_of_pos ha, abs_of_pos hb,
        abs_of_pos hs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]) <;> field_simp [ha.ne', hb.ne', hs.ne']
  · convert mul_le_mul_of_nonneg_left h4 (abs_nonneg c) using 1 <;>
      (try simp only [phiVV, abs_div, abs_mul, abs_pow, abs_of_pos hb,
        abs_of_pos hs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_pos (show 0 < a p+2*b p by positivity)]) <;>
      field_simp [ha.ne', hb.ne', hs.ne']
  · convert mul_le_mul_of_nonneg_left h5 (abs_nonneg c) using 1 <;>
      (try simp only [phiUVV, abs_div, abs_mul, abs_pow, abs_of_pos ha, abs_of_pos hb,
        abs_of_pos hs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), abs_of_pos (show 0 < a p+3*b p by positivity)]) <;>
      field_simp [ha.ne', hb.ne', hs.ne']
  · convert mul_le_mul_of_nonneg_left h6 (abs_nonneg c) using 1 <;>
      (try simp only [phiVVV, abs_div, abs_mul, abs_pow, abs_of_pos hb,
        abs_of_pos hs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
        abs_of_pos (show 0 < 3*(a p)^2+9*a p*b p+8*(b p)^2 by positivity)]) <;>
      field_simp [ha.ne', hb.ne', hs.ne']
  · convert mul_le_mul_of_nonneg_left h7 (sq_nonneg c) using 1 <;>
      (try simp only [logV, abs_div, abs_mul, abs_pow, abs_of_pos hb, abs_of_pos hs,
        abs_of_nonneg (sq_nonneg c), abs_of_nonneg (sub_nonneg.2 hba)]) <;>
      field_simp [ha.ne', hb.ne', hs.ne']
  · convert mul_le_mul_of_nonneg_left h8 (sq_nonneg c) using 1 <;>
      (try simp only [logVV, abs_div, abs_mul, abs_pow, abs_of_pos hb, abs_of_pos hs,
        abs_of_nonneg (sq_nonneg c), abs_of_nonneg hnum8]) <;>
      field_simp [ha.ne', hb.ne', hs.ne']

end CriticalCollapse.GarfEight
