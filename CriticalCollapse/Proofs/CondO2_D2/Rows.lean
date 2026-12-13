module

public import CriticalCollapse.Proofs.CondO2_D2.Lapse
public import CriticalCollapse.Proofs.O2Chain.D2IifPrimedRadius
public import CriticalCollapse.Proofs.O2Chain.D2IifScalarRows

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set O2Chain

set_option autoImplicit false

/-- The scalar rows for the Bondi source follow from the interface's
two own-chart scalar differences and primed outgoing radius log. -/
theorem scalarSourceRows {n : ℕ} {q θ η L H : ℝ}
    (hq : 0 ≤ q) (hθ : 0 < θ) (hθη : 2 * θ ≤ η)
    (hη1 : η ≤ 1) (hL : 0 < L) (hH : 0 < H) :
    ∃ C > 0, ∀ {s y ε d de f fe ψ ψe : ℝ},
      s ∈ Ioc 0 1 → y ∈ Ioc 0 1 → ε ∈ Ioc 0 1 →
      |Elem.uEps ε| ≤ s →
      let X := s ^ (q + 2)
      let Y := y ^ (2 * (n : ℝ) - 1)
      let ell := 1 + Real.log (1 / y)
      L * (X + Y) ≤ d → d ≤ H * (X + Y) → 0 < de →
      |Real.log de - Real.log d| ≤ H * ε * (1 + Real.log (1 / s)) →
      |f| ≤ H * (s ^ (q + 1) + y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) →
      |fe| ≤ H * (s ^ (q + 1) + y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) →
      |ψe - (1 - ε) * ψ| ≤ H * θ⁻¹ ^ 2 * ε * s ^ ((q - 1) / 2 - 2 * θ) →
      |fe - (1 - ε) * f| ≤ H * θ⁻¹ ^ 2 * ε *
        (s ^ (q + 1 - 2 * θ) + ell * y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) →
      let l := s ^ (-η)
      let m := l + y ^ (-η)
      let A := s ^ (-(1 / 2 : ℝ)) * y ^ (-(n : ℝ)) * min 1 (Y / X)
      |ψe - (1 - ε) * ψ| ≤ C * ε * l * s⁻¹ ∧
      |f / d| ≤ C * (s⁻¹ + A) ∧ |fe / de| ≤ C * (s⁻¹ + A) ∧
      |fe / de - (1 - ε) * (f / d)| ≤ C * ε * (l * s⁻¹ + m * A) := by
  have hη : 0 < η := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  obtain ⟨L', hL', hLL, J, hJ, HJ⟩ := o2D2_iifPrimedRadius hθ hθ1 hL hH
  let B := max 1 (max J H)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hHB : H ≤ B := (le_max_right J H).trans (le_max_right _ _)
  obtain ⟨C, hC, HC⟩ := o2D2_iifScalarRows (n := n) hq hθ hθη hL' hB
  refine ⟨C, hC, ?_⟩
  intro s y ε d de f fe ψ ψe hs hy he hcut X Y ell hd hdi hde hlog hf hfe hQ hP
  have he' : ε ∈ Icc 0 1 := ⟨he.1.le, he.2⟩
  have hε₀ := he.1.le
  have hs₀ := hs.1.le
  have hy₀ := hy.1.le
  have hJB : J ≤ B := (le_max_left J H).trans (le_max_right _ _)
  have hlog_y : 0 ≤ ell :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hy.1).mpr hy.2))
  have hXY : 0 < X + Y := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs.1 _)
    (Real.rpow_nonneg hy.1.le _)
  obtain ⟨hde', hδ⟩ := HJ he.1 he.2 hcut hXY hd hdi hde hlog
  have hell1 : ell ≤ B * η⁻¹ * y ^ (-η) := by
    apply (o2C2w_logLoss y η hy.1 hη hη1).trans
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity : 0 ≤ η⁻¹ * y ^ (-η)) (le_max_left _ _)
  -- Dividing the two own-chart derivatives preserves the physical quotient.
  have hφBound : |f| ≤ B * (s ^ (q + 1) + y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) :=
    hf.trans (by gcongr)
  have heBound : |fe| ≤ B * (s ^ (q + 1) + y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) :=
    hfe.trans (by gcongr)
  have hPBound : |fe - (1 - ε) * f| ≤ B * θ⁻¹ ^ 2 * ε *
        (s ^ (q + 1 - 2 * θ) + ell * y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) :=
    hP.trans (by gcongr)
  have hQBound : |ψe - (1 - ε) * ψ| ≤ B * θ⁻¹ ^ 2 * ε * s ^ ((q - 1) / 2 - 2 * θ) :=
    hQ.trans (by gcongr)
  exact HC hs hy he' (le_trans (mul_le_mul_of_nonneg_right hLL hXY.le) hd) hde'
    (hδ.trans (by gcongr))
    hφBound heBound hQBound hPBound hell1

/-- The relative lapse log and radius difference give the three lapse
product rows in the second scalar source. -/
theorem lapseSourceRows {q θ η B H : ℝ}
    (hqθ : 1 ≤ q + 2 - θ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hB : 0 < B) (hH : 0 < H) :
    ∃ C > 0, ∀ {s Y ε r re γ γe : ℝ},
      s ∈ Ioc 0 1 → 0 ≤ Y → ε ∈ Ioc 0 1 → |Elem.uEps ε| ≤ s →
      0 < γ → 0 < γe → 0 < r → 0 < re →
      let X := s ^ (q + 2)
      let T := X / (X + Y)
      r ≤ B * s → re ≤ B * s → γ ≤ B * s ^ q / (X + Y) →
      |re - r| ≤ H * ε * s ^ (q + 2 - θ) →
      |Real.log (γe / γ)| ≤ B * ε * (1 + Real.log (1 / s)) →
      |γ * r| ≤ C * T * s⁻¹ ∧ |γe * re| ≤ C * T * s⁻¹ ∧
      |γe * re - γ * r| ≤ C * ε * s ^ (-η) * T * s⁻¹ := by
  let E := Real.exp (B * (1 + Real.log 2))
  have hE : 0 < E := Real.exp_pos _
  let C := B^2 + E * B^2 + E * B^3 * η⁻¹ + H * B
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro s Y ε r re γ γe hs hy he hterm hg hge hr hre X T hR hRe hG hδ hlog
  have hε : 0 ≤ ε := he.1.le
  have hs0 := hs.1
  have hX : 0 < X := Real.rpow_pos_of_pos hs0 _
  have hT : 0 ≤ T := div_nonneg hX.le (add_nonneg hX.le hy)
  have hδ' : |re - r| ≤ H * ε * s := by
    apply hδ.trans
    have hp := Real.rpow_le_rpow_of_exponent_ge hs0 hs.2 hqθ
    rw [Real.rpow_one] at hp
    exact mul_le_mul_of_nonneg_left hp (mul_nonneg hH.le hε)
  obtain ⟨hγe, hrel⟩ := relativeLapse hg hge hB.le he.1 he.2 hterm hlog
  change γe / γ ≤ E at hγe
  have hUpper : γe ≤ E * γ := (div_le_iff₀ hg).mp hγe
  have hG' : γ * s ≤ B * T * s⁻¹ := by
    calc
      _ ≤ (B * s ^ q / (X + Y)) * s := mul_le_mul_of_nonneg_right hG hs0.le
      _ = _ := by
        dsimp only [T, X]
        rw [Real.rpow_add hs0 q 2, Real.rpow_two]
        field_simp
  have hGR : γ * r ≤ B^2 * T * s⁻¹ := by
    calc
      _ ≤ γ * (B * s) := mul_le_mul_of_nonneg_left hR hg.le
      _ = B * (γ * s) := by ring
      _ ≤ B * (B * T * s⁻¹) := mul_le_mul_of_nonneg_left hG' hB.le
      _ = _ := by ring
  have hGRe : γe * re ≤ E * B^2 * T * s⁻¹ := by
    calc
      _ ≤ (E * γ) * (B * s) := mul_le_mul hUpper hRe hre.le (mul_nonneg hE.le hg.le)
      _ = (E * B) * (γ * s) := by ring
      _ ≤ (E * B) * (B * T * s⁻¹) := mul_le_mul_of_nonneg_left hG' (by positivity)
      _ = _ := by ring
  have hrel' : |γe / γ - 1| ≤ E * B * ε * (η⁻¹ * s ^ (-η)) :=
    hrel.trans (mul_le_mul_of_nonneg_left (o2C2w_logLoss s η hs0 hη hη1) (by positivity))
  have hl : 1 ≤ s ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs0 hs.2
    (neg_nonpos.mpr hη.le)
  have hC₁ : B^2 ≤ C := by
    have h₁ : 0 ≤ E * B^2 := by positivity
    have h₂ : 0 ≤ E * B^3 * η⁻¹ := by positivity
    have h₃ : 0 ≤ H * B := by positivity
    dsimp only [C]
    linarith
  have hC₂ : E * B^2 ≤ C := by
    have h₂ : 0 ≤ E * B^3 * η⁻¹ := by positivity
    have h₃ : 0 ≤ H * B := by positivity
    dsimp only [C]
    linarith only [sq_nonneg B, h₂, h₃]
  have hC₃ : E * B^3 * η⁻¹ + H * B ≤ C := by
    have h₁ : 0 ≤ E * B^2 := by positivity
    dsimp only [C]
    linarith only [sq_nonneg B, h₁]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (mul_pos hg hr)]
    exact hGR.trans (by gcongr)
  · rw [abs_of_pos (mul_pos hge hre)]
    exact hGRe.trans (by gcongr)
  · have hsplit : γe * re - γ * r = (γe / γ - 1) * (γ * re) + γ * (re - r) := by
      field_simp
      ring
    have hGR' : γ * re ≤ B^2 * T * s⁻¹ := by
      calc
        _ ≤ γ * (B * s) := mul_le_mul_of_nonneg_left hRe hg.le
        _ = B * (γ * s) := by ring
        _ ≤ B * (B * T * s⁻¹) := mul_le_mul_of_nonneg_left hG' hB.le
        _ = _ := by ring
    rw [hsplit]
    calc
      _ ≤ |γe / γ - 1| * (γ * re) + γ * |re - r| := by
        simpa only [abs_mul, abs_of_pos hg, abs_of_pos (mul_pos hg hre)] using
          abs_add_le ((γe / γ - 1) * (γ * re)) (γ * (re - r))
      _ ≤ (E * B * ε * (η⁻¹ * s ^ (-η))) * (B^2 * T * s⁻¹) +
          γ * (H * ε * s) := by gcongr
      _ = (E * B^3 * η⁻¹) * ε * s ^ (-η) * T * s⁻¹ + (H * ε) * (γ * s) := by ring
      _ ≤ (E * B^3 * η⁻¹) * ε * s ^ (-η) * T * s⁻¹ +
          (H * ε) * (B * T * s⁻¹) := by gcongr
      _ ≤ (E * B^3 * η⁻¹) * ε * s ^ (-η) * T * s⁻¹ +
          (H * ε) * (B * T * s⁻¹) * s ^ (-η) :=
        add_le_add_right (le_mul_of_one_le_right (by positivity) hl) _
      _ = (E * B^3 * η⁻¹ + H * B) * ε * s ^ (-η) * T * s⁻¹ := by ring
      _ ≤ _ := by gcongr

end CriticalCollapse.Cond.O2D2
