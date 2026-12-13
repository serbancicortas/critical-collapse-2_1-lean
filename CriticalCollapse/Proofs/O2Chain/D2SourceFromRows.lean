module

public import CriticalCollapse.Proofs.O2Chain.RefinedSourceBound
public import CriticalCollapse.Proofs.O2Chain.RadiusQuotientErrors

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (RR-63D-64C1 §§3.4–3.5): the refined source
envelope follows from first-order scalar and radius rows and a bound on
the single lapse-radius product defect. The inverse-square and cubic
coefficient differences follow in the proof. -/
theorem o2D2_refinedSource_from_rows (Λ L H : ℝ) (hL : 0 < L) (hH : 0 < H) :
    ∃ C > 0, ∀ {D De : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
      {p : ℝ × ℝ} {ε s b l m T : ℝ},
      ε ∈ Set.Icc 0 1 → 0 < s → 0 ≤ b → 1 ≤ l → l ≤ m → T ∈ Set.Icc 0 1 →
      let a := s⁻¹
      let t := bondiRadial D r φ p
      let te := bondiRadial De re φe p
      let g := Model2.renormLapse D Ω2 r p * r p
      let ge := Model2.renormLapse De Ω2e re p * re p
      L * s ≤ r p → L * s ≤ re p → r p ≤ H * s → re p ≤ H * s →
      |re p - r p| ≤ H * ε * l * s →
      |partialU D r p| ≤ H → |partialU De re p| ≤ H →
      |partialU De re p - partialU D r p| ≤ H * ε * l →
      |partialU D φ p| ≤ H * a →
      |partialU De φe p - (1 - ε) * partialU D φ p| ≤ H * ε * l * a →
      |t| ≤ H * (a + b) → |te| ≤ H * (a + b) →
      |te - (1 - ε) * t| ≤ H * ε * (l * a + m * b) →
      |g| ≤ H * T * a → |ge| ≤ H * T * a →
      |ge - g| ≤ H * ε * l * T * a →
      |bondiSecondSource Λ De Ω2e re φe p -
        (1 - ε) * bondiSecondSource Λ D Ω2 r φ p| ≤
        C * ε * (l * a ^ 3 + m * a ^ 2 * b + m * T * b ^ 3) := by
  let J := L⁻¹
  have hJ : 0 < J := inv_pos.mpr hL
  let K := 1 + (H + (H ^ 2 + H) + (2 * H ^ 2 + H) + J ^ 2 + 2 * J ^ 3 * H +
    H * J + (H * J + H ^ 2 * J ^ 2) + H ^ 2 + 2 * H ^ 2)
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hcoeff (c : ℝ) (hc : c ∈ ({H, H ^ 2 + H, 2 * H ^ 2 + H, J ^ 2, 2 * J ^ 3 * H,
      H * J, H * J + H ^ 2 * J ^ 2, H ^ 2, 2 * H ^ 2} : Finset ℝ)) : c ≤ K := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h | h | h | h | h | h | h | h <;> subst c <;>
      apply sub_nonneg.mp <;> dsimp only [K] <;> ring_nf <;> positivity
  have hHK : H ≤ K := hcoeff _ (by simp)
  refine ⟨(2 + 20 * |Λ|) * K ^ 4, by positivity, ?_⟩
  intro D De Ω2 r φ Ω2e re φe p ε s b l m T hε hs hb hl hlm hT a t te g ge
    hrlo hrelo hrhi hrehi hδr hru hrue hδru hψ hQ ht hte hδt hg hge hδg
  have ha : 0 < a := inv_pos.mpr hs
  have hsa : s * a = 1 := mul_inv_cancel₀ hs.ne'
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hm0 : 0 ≤ m := hl0.trans hlm
  have hε0 := hε.1
  have hT0 := hT.1
  have hr : 0 < r p := (mul_pos hL hs).trans_le hrlo
  have hre : 0 < re p := (mul_pos hL hs).trans_le hrelo
  have hInv {v : ℝ} (hv : L * s ≤ v) : |v⁻¹| ≤ J * a := by
    have hv0 := (mul_pos hL hs).trans_le hv
    rw [abs_of_pos (inv_pos.mpr hv0), ← mul_inv]
    exact inv_anti₀ (mul_pos hL hs) hv
  have hIr := hInv hrlo
  have hIre := hInv hrelo
  have hISq : |(re p ^ 2)⁻¹| ≤ J ^ 2 * a ^ 2 := by
    rw [← inv_pow, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg ((re p)⁻¹)) hIre 2).trans_eq (mul_pow J a 2)
  have hISqErr : |(re p ^ 2)⁻¹ - (r p ^ 2)⁻¹| ≤ (2 * J ^ 3 * H) * ε * l * a ^ 2 := by
    calc
      _ ≤ 2 * (J * a) ^ 3 * |re p - r p| :=
        o2D2_inverseSquareError hr.ne' hre.ne' (by positivity) hIr hIre
      _ ≤ 2 * (J * a) ^ 3 * (H * ε * l * s) :=
        mul_le_mul_of_nonneg_left hδr (by positivity)
      _ = _ := by linear_combination (2 * J ^ 3 * H * ε * l * a ^ 2) * hsa
  let γ := Model2.renormLapse D Ω2 r p
  let γe := Model2.renormLapse De Ω2e re p
  have hgId : γe = ge * (re p)⁻¹ := by dsimp only [ge, γe]; field_simp
  have hDif : γe - γ = (ge - g) * (re p)⁻¹ - g * (re p - r p) * ((r p)⁻¹ * (re p)⁻¹) := by
    dsimp only [ge, g, γe, γ]
    field_simp
    <;> ring
  have hγe : |γe| ≤ (H * J) * a ^ 2 := by
    rw [hgId, abs_mul]
    calc
      _ ≤ (H * T * a) * (J * a) := mul_le_mul hge hIre (abs_nonneg _) (by positivity)
      _ ≤ (H * 1 * a) * (J * a) := by gcongr; exact hT.2
      _ = _ := by ring
  have hδγ : |γe - γ| ≤ (H * J + H ^ 2 * J ^ 2) * ε * l * a ^ 2 := by
    rw [hDif]
    calc
      _ ≤ |(ge - g) * (re p)⁻¹| + |g * (re p - r p) * ((r p)⁻¹ * (re p)⁻¹)| := abs_sub _ _
      _ ≤ (H * ε * l * T * a) * (J * a) + ((H * T * a) * (H * ε * l * s)) * ((J * a) * (J * a)) := by
        simp only [abs_mul]
        gcongr
      _ = (H * J + H ^ 2 * J ^ 2) * ε * l * T * a ^ 2 := by
        linear_combination (H ^ 2 * J ^ 2 * ε * l * T * a ^ 2) * hsa
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hT.2
          (show 0 ≤ (H * J + H ^ 2 * J ^ 2) * ε * l * a ^ 2 by positivity)
        linarith only [h, show (H * J + H ^ 2 * J ^ 2) * ε * l * T * a ^ 2 =
          ((H * J + H ^ 2 * J ^ 2) * ε * l * a ^ 2) * T by ring]
  have hProd {v γ₀ : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ H * s) (hg₀ : |γ₀ * v| ≤ H * T * a) :
      |γ₀ * v ^ 2| ≤ H ^ 2 * T := by
    rw [show γ₀ * v ^ 2 = (γ₀ * v) * v by ring, abs_mul, abs_of_nonneg hv0]
    calc
      _ ≤ (H * T * a) * (H * s) := mul_le_mul hg₀ hv hv0 (by positivity)
      _ = _ := by linear_combination (H ^ 2 * T) * hsa
  have hδProd : |γe * re p ^ 2 - γ * r p ^ 2| ≤ 2 * H ^ 2 * ε * l * T := by
    rw [show γe * re p ^ 2 - γ * r p ^ 2 = (ge - g) * re p + g * (re p - r p) by
      dsimp only [ge, g, γe, γ]; ring]
    calc
      _ ≤ |(ge - g) * re p| + |g * (re p - r p)| := abs_add_le _ _
      _ ≤ (H * ε * l * T * a) * (H * s) + (H * T * a) * (H * ε * l * s) := by
        rw [abs_mul, abs_mul, abs_of_pos hre]
        gcongr
      _ = _ := by linear_combination (2 * H ^ 2 * ε * l * T) * hsa
  obtain ⟨hNu, hδNu⟩ := o2D2_sourceNumeratorBound hε.1 hε.2 ha.le hb
    (zero_le_one.trans hl) hlm hH.le hru hrue ht hδt hδru hψ hQ
  apply o2D2_refinedSourceBound hε.1 hε.2 ha.le hb hl hlm hK hT.1 hT.2
  · exact ht.trans (by gcongr)
  · exact hte.trans (by gcongr)
  · exact hδt.trans (by gcongr)
  · exact hNu.trans (by gcongr; exact hcoeff _ (by simp))
  · exact hδNu.trans (by gcongr; exact hcoeff _ (by simp))
  · exact hISq.trans (by gcongr; exact hcoeff _ (by simp))
  · exact hISqErr.trans (by gcongr; exact hcoeff _ (by simp))
  · exact hγe.trans (by gcongr; exact hcoeff _ (by simp))
  · exact hδγ.trans (by gcongr; exact hcoeff _ (by simp))
  · exact (hProd hre.le hrehi hge).trans (by gcongr; exact hcoeff _ (by simp))
  · exact hδProd.trans (by gcongr; exact hcoeff _ (by simp))
  · exact (hProd hr.le hrhi hg).trans (by gcongr; exact hcoeff _ (by simp))

end CriticalCollapse.O2Chain
