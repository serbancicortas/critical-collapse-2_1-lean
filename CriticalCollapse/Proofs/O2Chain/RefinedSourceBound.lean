module

public import CriticalCollapse.Proofs.O2Chain.RefinedCubic

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-D2 (RR-63D-64C1 sections 3.2, 3.4--3.6):
the actual three source terms have a refined pointwise envelope. The
larger loss m occurs only on terms with the second scalar amplitude b.
The genuine cubic scaling error is included. These are numerical source
clauses, not hypotheses purporting to be full graph predecessors. -/
theorem o2D2_refinedSourceBound
    {Λ ε a b l m H G : ℝ} {D De : Set (ℝ × ℝ)}
    {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 1 ≤ l) (hlm : l ≤ m) (hH : 1 ≤ H) (hG : 0 ≤ G) (hG1 : G ≤ 1) :
    let γ := Model2.renormLapse D Ω2 r p
    let γe := Model2.renormLapse De Ω2e re p
    let t := bondiRadial D r φ p
    let te := bondiRadial De re φe p
    let nu := partialU D r p * t + partialU D φ p
    let δnu := partialU De re p * te + partialU De φe p - (1 - ε) * nu
    |t| ≤ H * (a + b) → |te| ≤ H * (a + b) →
    |te - (1 - ε) * t| ≤ H * ε * (l * a + m * b) →
    |nu| ≤ H * (a + b) → |δnu| ≤ H * ε * (l * a + m * b) →
    |(re p ^ 2)⁻¹| ≤ H * a ^ 2 →
    |(re p ^ 2)⁻¹ - (r p ^ 2)⁻¹| ≤ H * ε * l * a ^ 2 →
    |γe| ≤ H * a ^ 2 → |γe - γ| ≤ H * ε * l * a ^ 2 →
    |γe * re p ^ 2| ≤ H * G →
    |γe * re p ^ 2 - γ * r p ^ 2| ≤ H * ε * l * G →
    |γ * r p ^ 2| ≤ H * G →
    |bondiSecondSource Λ De Ω2e re φe p -
      (1 - ε) * bondiSecondSource Λ D Ω2 r φ p| ≤
      (2 + 20 * |Λ|) * H ^ 4 * ε *
        (l * a ^ 3 + m * a ^ 2 * b + m * G * b ^ 3) := by
  intro γ γe t te nu δnu ht hte hdt hnu hdnu hire hdir hge hdge hGe hdGe hGb
  let U := a + b
  let F := l * a + m * b
  let Z := l * a ^ 3 + m * a ^ 2 * b + m * G * b ^ 3
  have hl0 : 0 ≤ l := by linarith
  have hm0 : 0 ≤ m := hl0.trans hlm
  have hH0 : 0 ≤ H := by linarith
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hscale : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hUloss : l * U ≤ F := by
    dsimp [U, F]
    nlinarith only [mul_le_mul_of_nonneg_right hlm hb]
  have hAF : a ^ 2 * F ≤ Z := by
    dsimp [F, Z]
    nlinarith only [mul_nonneg hm0 (mul_nonneg hG (pow_nonneg hb 3))]
  have hHpow : H ^ 2 ≤ H ^ 4 := by
    have h1 : 1 ≤ H ^ 2 := by nlinarith only [hH, sq_nonneg (H - 1)]
    nlinarith only [h1, sq_nonneg (H ^ 2 - 1)]
  have hTA : |(3 / 4 : ℝ) * (δnu / re p ^ 2 +
      (1 - ε) * nu * ((re p ^ 2)⁻¹ - (r p ^ 2)⁻¹))| ≤ 2 * H ^ 2 * ε * Z := by
    have hterm : |δnu / re p ^ 2 +
        (1 - ε) * nu * ((re p ^ 2)⁻¹ - (r p ^ 2)⁻¹)| ≤
        (H * ε * F) * (H * a ^ 2) + 1 * (H * U) * (H * ε * l * a ^ 2) := by
      calc
        _ ≤ |δnu / re p ^ 2| +
            |(1 - ε) * nu * ((re p ^ 2)⁻¹ - (r p ^ 2)⁻¹)| := abs_add_le _ _
        _ ≤ _ := by
          simp only [div_eq_mul_inv, abs_mul]
          exact add_le_add (mul_le_mul hdnu hire (abs_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul hscale hnu (abs_nonneg _) zero_le_one) hdir
              (abs_nonneg _) (by positivity))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    calc
      _ ≤ (3 / 4 : ℝ) * ((H * ε * F) * (H * a ^ 2) +
          1 * (H * U) * (H * ε * l * a ^ 2)) := by gcongr
      _ ≤ 2 * H ^ 2 * ε * (a ^ 2 * F) := by
        nlinarith only [mul_le_mul_of_nonneg_left hUloss
          (show 0 ≤ H ^ 2 * ε * a ^ 2 by positivity),
          mul_nonneg (show 0 ≤ H ^ 2 * ε * a ^ 2 by positivity) hF]
      _ ≤ _ := by gcongr
  have hTB : |(3 * Λ / 4) * (γe * (te - (1 - ε) * t) +
      (1 - ε) * t * (γe - γ))| ≤ 2 * |Λ| * H ^ 2 * ε * Z := by
    have hterm : |γe * (te - (1 - ε) * t) + (1 - ε) * t * (γe - γ)| ≤
        (H * a ^ 2) * (H * ε * F) + 1 * (H * U) * (H * ε * l * a ^ 2) := by
      calc
        _ ≤ |γe * (te - (1 - ε) * t)| + |(1 - ε) * t * (γe - γ)| := abs_add_le _ _
        _ ≤ _ := by
          simp only [abs_mul]
          exact add_le_add (mul_le_mul hge hdt (abs_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul hscale ht (abs_nonneg _) zero_le_one) hdge
              (abs_nonneg _) (by positivity))
    have hcoeff : |3 * Λ / 4| = (3 / 4 : ℝ) * |Λ| := by
      rw [abs_div, abs_mul]
      norm_num
      ring
    rw [abs_mul, hcoeff]
    calc
      _ ≤ ((3 / 4 : ℝ) * |Λ|) * ((H * a ^ 2) * (H * ε * F) +
          1 * (H * U) * (H * ε * l * a ^ 2)) := by gcongr
      _ ≤ 2 * |Λ| * H ^ 2 * ε * (a ^ 2 * F) := by
        have hh := mul_le_mul_of_nonneg_left hUloss
          (show 0 ≤ |Λ| * H ^ 2 * ε * a ^ 2 by positivity)
        nlinarith only [hh, mul_nonneg (show 0 ≤ |Λ| * H ^ 2 * ε * a ^ 2 by positivity) hF]
      _ ≤ _ := by gcongr
  have htScaled : |(1 - ε) * t| ≤ H * U := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hscale (abs_nonneg t)).trans (by simpa [U] using ht)
  have hcubic : |te ^ 3 - (1 - ε) ^ 3 * t ^ 3| ≤
      3 * (H * U) ^ 2 * (H * ε * F) := by
    have hh := o2D2_cubicDifference (show 0 ≤ H * U by positivity) hte htScaled
    rw [mul_pow] at hh
    exact hh.trans (by gcongr)
  have hscaling : |ε * (2 - ε) * (1 - ε)| ≤ 2 * ε := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hε
      (show 0 ≤ 2 - ε by linarith only [hε1]))
      (show 0 ≤ 1 - ε by linarith only [hε1]))]
    have hh : (2 - ε) * (1 - ε) ≤ 2 := by
      nlinarith only [hε, mul_nonneg hε (show 0 ≤ 1 - ε by linarith only [hε1])]
    nlinarith only [mul_le_mul_of_nonneg_left hh hε]
  have hTC : |(Λ / 2) * (γe * re p ^ 2 * (te ^ 3 - (1 - ε) ^ 3 * t ^ 3) +
      (1 - ε) ^ 3 * t ^ 3 * (γe * re p ^ 2 - γ * r p ^ 2) -
      ε * (2 - ε) * (1 - ε) * γ * r p ^ 2 * t ^ 3)| ≤
      18 * |Λ| * H ^ 4 * ε * Z := by
    have hterm : |γe * re p ^ 2 * (te ^ 3 - (1 - ε) ^ 3 * t ^ 3) +
        (1 - ε) ^ 3 * t ^ 3 * (γe * re p ^ 2 - γ * r p ^ 2) -
        ε * (2 - ε) * (1 - ε) * γ * r p ^ 2 * t ^ 3| ≤
        (H * G) * (3 * (H * U) ^ 2 * (H * ε * F)) +
          1 * (H * U) ^ 3 * (H * ε * l * G) +
          (2 * ε) * (H * G) * (H * U) ^ 3 := by
      calc
        _ ≤ |γe * re p ^ 2 * (te ^ 3 - (1 - ε) ^ 3 * t ^ 3)| +
            |(1 - ε) ^ 3 * t ^ 3 * (γe * re p ^ 2 - γ * r p ^ 2)| +
            |ε * (2 - ε) * (1 - ε) * γ * r p ^ 2 * t ^ 3| :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by
          simp only [abs_mul, abs_pow]
          have hp : |1 - ε| ^ 3 ≤ (1 : ℝ) := by simpa using pow_le_pow_left₀ (abs_nonneg (1-ε)) hscale 3
          have ht3 : |t| ^ 3 ≤ (H * U) ^ 3 := by gcongr
          exact add_le_add
            (add_le_add (mul_le_mul
              (show |γe| * |re p| ^ 2 ≤ H * G by simpa only [abs_mul, abs_pow] using hGe)
              hcubic (abs_nonneg _) (by positivity))
              (mul_le_mul (mul_le_mul hp ht3 (by positivity) zero_le_one) hdGe
                (abs_nonneg _) (by positivity)))
            (by
              have heq : |ε| * |2 - ε| * |1 - ε| * |γ| * |r p| ^ 2 * |t| ^ 3 =
                  |ε * (2 - ε) * (1 - ε)| * |γ * r p ^ 2| * |t| ^ 3 := by
                simp only [abs_mul, abs_pow]
                ring
              rw [heq]
              exact mul_le_mul (mul_le_mul hscaling hGb (abs_nonneg _) (by positivity)) ht3
                (by positivity) (by positivity))
    have href := o2D2_refinedCubicErrors ha hb hl0 hlm hG hG1
    have href' : G * (F * U ^ 2 + l * U ^ 3) ≤ 12 * Z := by
      dsimp [F, U, Z]
      exact href.trans (by
        nlinarith only [mul_nonneg hl0 (pow_nonneg ha 3),
          mul_nonneg hm0 (mul_nonneg hG (pow_nonneg hb 3))])
    have hcoarse : (H * G) * (3 * (H * U) ^ 2 * (H * ε * F)) +
          1 * (H * U) ^ 3 * (H * ε * l * G) +
          (2 * ε) * (H * G) * (H * U) ^ 3 ≤
        3 * H ^ 4 * ε * (G * (F * U ^ 2 + l * U ^ 3)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hl
        (show 0 ≤ 2 * H ^ 4 * ε * G * U ^ 3 by positivity)]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (|Λ| / 2) * (3 * H ^ 4 * ε * (G * (F * U ^ 2 + l * U ^ 3))) := by
        gcongr
        exact hterm.trans hcoarse
      _ ≤ (|Λ| / 2) * (3 * H ^ 4 * ε * (12 * Z)) := by gcongr
      _ = _ := by ring
  have hid : bondiSecondSource Λ De Ω2e re φe p -
      (1 - ε) * bondiSecondSource Λ D Ω2 r φ p =
      (3 / 4 : ℝ) * (δnu / re p ^ 2 +
        (1 - ε) * nu * ((re p ^ 2)⁻¹ - (r p ^ 2)⁻¹)) -
      (3 * Λ / 4) * (γe * (te - (1 - ε) * t) + (1 - ε) * t * (γe - γ)) -
      (Λ / 2) * (γe * re p ^ 2 * (te ^ 3 - (1 - ε) ^ 3 * t ^ 3) +
        (1 - ε) ^ 3 * t ^ 3 * (γe * re p ^ 2 - γ * r p ^ 2) -
        ε * (2 - ε) * (1 - ε) * γ * r p ^ 2 * t ^ 3) := by
    rw [o2D2_sourceExpanded, o2D2_sourceExpanded]
    dsimp [δnu, nu, t, te, γ, γe]
    simp only [div_eq_mul_inv]
    ring
  rw [hid]
  calc
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * H ^ 2 * ε * Z + 2 * |Λ| * H ^ 2 * ε * Z +
        18 * |Λ| * H ^ 4 * ε * Z := add_le_add (add_le_add hTA hTB) hTC
    _ ≤ (2 + 20 * |Λ|) * H ^ 4 * ε * Z := by
      have h1 := mul_le_mul_of_nonneg_right hHpow (show 0 ≤ 2 * ε * Z by positivity)
      have h2 := mul_le_mul_of_nonneg_right hHpow (show 0 ≤ 2 * |Λ| * ε * Z by positivity)
      nlinarith only [h1, h2]

end CriticalCollapse.O2Chain
