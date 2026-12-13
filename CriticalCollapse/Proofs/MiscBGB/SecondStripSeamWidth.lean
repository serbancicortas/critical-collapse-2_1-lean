module

public import CriticalCollapse.Proofs.MiscBGB.SecondStripBackgroundII
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData Rrx294

/-- S2-SLOPE-E and S2-K20 (BDFAM-CLOSE §2.6).
At fixed cosmological constant the actual source seam supplies the three
unrenormalized width comparisons, with the coefficient chosen before
the sign of c and the perturbation. -/
theorem secondStrip_source_seam_widths {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ K ≥ (1 : ℝ), ∀ c eps : ℝ, c^2 = 1-1/(2*(n:ℝ)) → 0 < eps → eps ≤ 1/16 →
      let a : ℝ := 1-1/(2*(n:ℝ))
      let V := epsilonVSeam n c Lambda eps
      |V| ≤ K * |uEps eps| ^ (1/(n:ℝ)) ∧
      |V| ^ n ≤ 2 * K ^ n * |uEps eps| ^ ((a + 2)/2) ∧
      |V| ^ (2*n) ≤ 4 * K ^ (2*n) * |uEps eps| ^ (a+2) := by
  have hc0 := b0Par_c_sq n hn
  obtain ⟨K,hK,HK⟩ := secondStrip_uniform_source_width hn hc0 hLambda
  refine ⟨K,hK,?_⟩
  intro c eps hc he he16 a V
  have hs : (cEps c eps)^2 = (cEps (b0c n) eps)^2 := by
    simp only [cEps, mul_pow, hc, hc0]
  have hcurve : epsilonSeam c Lambda eps = epsilonSeam (b0c n) Lambda eps := by
    unfold epsilonSeam vCurveEps zEps alphaEps
    rw [hs]
  have hVeq : V = b0Vchart n (epsilonSeam (b0c n) Lambda eps) := by
    dsimp only [V, epsilonVSeam, b0Vchart]
    rw [hcurve]
  have hU : 0 < |uEps eps| := abs_pos.mpr (uEps_neg he).ne
  have hL : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  have hseam0 : epsilonSeam (b0c n) Lambda eps < 0 := by
    unfold epsilonSeam vCurveEps
    rw [neg_mul, neg_mul]
    exact neg_neg_of_pos (mul_pos (mul_pos
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hU _))
  have hWidth : |V| ≤ K * |uEps eps| ^ ((a+2)/(2*(n:ℝ))) := by
    rw [hVeq]
    simpa only [hc0, a] using
      HK eps (uEps eps) (epsilonSeam (b0c n) Lambda eps) he he16 le_rfl hseam0 le_rfl
  have hU1 : |uEps eps| ≤ 1 := by
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_pos.mpr he).le)
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha0 : 0 ≤ a := by
    have h := (strip_exponent_margins hn).1
    dsimp only [a]
    linarith only [h]
  have hExp : 1/(n:ℝ) ≤ (a+2)/(2*(n:ℝ)) := by
    have h := (div_le_div_iff_of_pos_right (show 0 < 2*(n:ℝ) by positivity)).2
      (show (2:ℝ) ≤ a+2 by linarith only [ha0])
    convert h using 1
    field_simp
  have hPower (k : ℕ) :
      |V|^k ≤ K^k * |uEps eps|^(((a+2)/(2*(n:ℝ)))*(k:ℝ)) := by
    calc
      _ ≤ (K * |uEps eps|^((a+2)/(2*(n:ℝ))))^k := pow_le_pow_left₀ (abs_nonneg _) hWidth _
      _ = _ := by rw [mul_pow, ← Real.rpow_natCast (|uEps eps| ^ _), ← Real.rpow_mul hU.le]
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hN := hPower n
  have h2N := hPower (2*n)
  rw [show (a+2)/(2*(n:ℝ))*(n:ℝ) = (a+2)/2 by field_simp] at hN
  rw [show (a+2)/(2*(n:ℝ))*((2*n : ℕ):ℝ) = a+2 by push_cast; field_simp] at h2N
  exact ⟨hWidth.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hExp) hK0), hN.trans (by
      have hh : 0 ≤ K^n * |uEps eps|^((a+2)/2) := by positivity
      nlinarith only [hh]), h2N.trans (by
      have hh : 0 ≤ K^(2*n) * |uEps eps|^(a+2) := by positivity
      nlinarith only [hh])⟩

end CriticalCollapse.MiscBGB
