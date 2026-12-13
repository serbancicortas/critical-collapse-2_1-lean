module

public import CriticalCollapse.Proofs.O2Chain.D2ScalarComparison

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-D2 (RR-63D-64C1 §3.4 and II-F-CLOSE §4.6): convert
the refined IIF-PHI estimates into the scalar rows of the Bondi source.
The outgoing scalar and radius derivatives use each field's own chart.
The `|V|` loss occurs only on the outgoing amplitude. -/
theorem o2D2_iifScalarRows {n : ℕ} {q θ η L H : ℝ}
    (hq : 0 ≤ q) (hθ : 0 < θ) (hθη : 2 * θ ≤ η)
    (hL : 0 < L) (hH : 0 < H) :
    ∃ C > 0, ∀ {s y ε d de f fe ψ ψe : ℝ},
      s ∈ Ioc 0 1 → y ∈ Ioc 0 1 → ε ∈ Icc 0 1 →
      let X := s ^ (q + 2)
      let Y := y ^ (2 * (n : ℝ) - 1)
      let ell := 1 + Real.log (1 / y)
      L * (X + Y) ≤ d → L * (X + Y) ≤ de →
      |de - d| ≤ H * ε * s ^ (-θ) * (X + Y) →
      |f| ≤ H * (s ^ (q + 1) + y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) →
      |fe| ≤ H * (s ^ (q + 1) + y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) →
      |ψe - (1 - ε) * ψ| ≤ H * θ⁻¹ ^ 2 * ε * s ^ ((q - 1) / 2 - 2 * θ) →
      |fe - (1 - ε) * f| ≤ H * θ⁻¹ ^ 2 * ε *
        (s ^ (q + 1 - 2 * θ) + ell * y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ))) →
      ell ≤ H * η⁻¹ * y ^ (-η) →
      let l := s ^ (-η)
      let m := l + y ^ (-η)
      let A := s ^ (-(1 / 2 : ℝ)) * y ^ (-(n : ℝ)) * min 1 (Y / X)
      |ψe - (1 - ε) * ψ| ≤ C * ε * l * s⁻¹ ∧
        |f / d| ≤ C * (s⁻¹ + A) ∧ |fe / de| ≤ C * (s⁻¹ + A) ∧
        |fe / de - (1 - ε) * (f / d)| ≤ C * ε * (l * s⁻¹ + m * A) := by
  let J := H + H * θ⁻¹ ^ 2 * (1 + H * η⁻¹)
  have hη0 : 0 ≤ η := by linarith
  have hJ : 0 < J :=
    add_pos_of_pos_of_nonneg hH (by positivity)
  refine ⟨J + J / L + (J / L) ^ 2, by positivity, ?_⟩
  intro s y ε d de f fe ψ ψe hs hy hε X Y ell hd hde hdd hf hfe hQ hP hell l m A
  have hs0 : 0 < s := hs.1
  have hyPos : 0 < y := hy.1
  have he0 : 0 ≤ ε := hε.1
  let a := s⁻¹
  let b := s ^ (-(1 / 2 : ℝ)) * y ^ (-(n : ℝ))
  have ha : 0 ≤ a := inv_nonneg.mpr hs.1.le
  have hb : 0 ≤ b := by positivity
  have hl : 0 ≤ l := Real.rpow_nonneg hs.1.le _
  have hy0 := Real.rpow_nonneg hy.1.le (-η)
  have hlm : l ≤ m := le_add_of_nonneg_right hy0
  have hA : 0 ≤ A :=
    mul_nonneg hb (le_min zero_le_one (div_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg hs.1.le _)))
  have hX : 0 < X := Real.rpow_pos_of_pos hs.1 _
  have hY : 0 ≤ Y := Real.rpow_nonneg hy.1.le _
  have hH' : H ≤ J := le_add_of_nonneg_right (by positivity)
  have hJθ : H * θ⁻¹ ^ 2 ≤ J := by
    dsimp only [J]
    nlinarith only [mul_nonneg (show 0 ≤ H * θ⁻¹ ^ 2 by positivity)
      (show 0 ≤ H * η⁻¹ by positivity), hH]
  have hJη : H * θ⁻¹ ^ 2 * (H * η⁻¹) ≤ J := by
    dsimp only [J]
    nlinarith only [show 0 ≤ H * θ⁻¹ ^ 2 by positivity, hH]
  have haX : a * X = s ^ (q + 1) := by
    dsimp only [a, X]
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs.1]
    congr 1
    ring
  have hbY : b * Y = y ^ ((n : ℝ) - 1) * s ^ (-(1 / 2 : ℝ)) := by
    dsimp only [b, Y]
    rw [mul_assoc, ← Real.rpow_add hy.1]
    rw [show -(n : ℝ) + (2 * (n : ℝ) - 1) = (n : ℝ) - 1 by ring, mul_comm]
  have hQs : s ^ ((q - 1) / 2 - 2 * θ) ≤ l * a := by
    dsimp only [l, a]
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs.1]
    exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith)
  have hPs : s ^ (q + 1 - 2 * θ) ≤ l * a * X := by
    rw [mul_assoc, haX]
    dsimp only [l]
    rw [← Real.rpow_add hs.1]
    exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith)
  have hδ : |de - d| ≤ J * ε * l * (X + Y) := by
    refine hdd.trans ?_
    have hpow : s ^ (-θ) ≤ l :=
      Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith)
    gcongr
  have hf' : |f| ≤ J * (a * X + b * Y) := by
    rw [haX, hbY]
    exact hf.trans (mul_le_mul_of_nonneg_right hH' (by positivity))
  have hfe' : |fe| ≤ J * (a * X + b * Y) := by
    rw [haX, hbY]
    exact hfe.trans (mul_le_mul_of_nonneg_right hH' (by positivity))
  have hP' : |fe - (1 - ε) * f| ≤ J * ε * (l * a * X + m * b * Y) := by
    have hmY : y ^ (-η) ≤ m := le_add_of_nonneg_left hl
    rw [mul_assoc ell, ← hbY] at hP
    refine hP.trans ?_
    calc
      _ = H * θ⁻¹ ^ 2 * ε * s ^ (q + 1 - 2 * θ) +
          H * θ⁻¹ ^ 2 * ε * ell * b * Y := by ring
      _ ≤ J * ε * (l * a * X) + J * ε * m * b * Y := by
        refine add_le_add (by gcongr) ?_
        have hEll := mul_le_mul_of_nonneg_left hell
          (show 0 ≤ H * θ⁻¹ ^ 2 * ε by positivity)
        have hProduct : H * θ⁻¹ ^ 2 * ε * ell ≤ J * ε * m := by
          calc
            _ ≤ H * θ⁻¹ ^ 2 * ε * (H * η⁻¹ * y ^ (-η)) := hEll
            _ = (H * θ⁻¹ ^ 2 * (H * η⁻¹)) * ε * y ^ (-η) := by ring
            _ ≤ _ := by gcongr
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hProduct hb) hY
      _ = _ := by ring
  obtain ⟨hfB, hfeB, hdiff⟩ :=
    o2D2_scalarComparison hX hY ha hb hl hlm hε hL hJ.le hd hde hδ hf' hfe' hP'
  have h0 : 0 ≤ J / L := by positivity
  have hCA : J / L ≤ J + J / L + (J / L) ^ 2 := by linarith only [hJ.le, sq_nonneg (J / L)]
  have hCD : J / L + (J / L) ^ 2 ≤ J + J / L + (J / L) ^ 2 := by linarith only [hJ.le]
  have hCQ : H * θ⁻¹ ^ 2 ≤ J + J / L + (J / L) ^ 2 := by
    linarith only [hJθ, h0, sq_nonneg (J / L)]
  refine ⟨hQ.trans ?_, hfB.trans ?_, hfeB.trans ?_, hdiff.trans ?_⟩
  · calc
      _ ≤ (J + J / L + (J / L) ^ 2) * ε * (l * a) := by gcongr
      _ = _ := by dsimp only [a]; ring
  · exact mul_le_mul_of_nonneg_right hCA (add_nonneg ha hA)
  · exact mul_le_mul_of_nonneg_right hCA (add_nonneg ha hA)
  · rw [mul_assoc m b]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD he0)
      (add_nonneg (mul_nonneg hl ha) (mul_nonneg (hl.trans hlm) hA))

end CriticalCollapse.O2Chain
