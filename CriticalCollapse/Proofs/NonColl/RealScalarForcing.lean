module

public import CriticalCollapse.Proofs.Phias301.FaCancellation

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Phias301

/-- Graph node L94-AUDIT (L1294-CLOSE §2, source L.1463–1467):
the approximate scalar forcing cancellation and quantitative bound extend
on the negative-v region to every real parameter in the model range. -/
theorem l94Audit_realScalarForcing {c Λ : ℝ} (hc : c ≠ 0)
    (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ θC : ℝ → ℝ, ∀ φa : ℝ × ℝ → ℝ,
        let R := regionII c Λ uIn
        ContDiffOn ℝ 1 (thetaA c Λ θC) R →
        (∀ q ∈ R, partialU R (thetaA c Λ θC) q =
          -(Λ / 2) * (-q.1 / 2) * gammaA c Λ q * thetaA c Λ θC q) →
        (∀ q ∈ R, partialV R φa q =
          thetaA c Λ θC q * dvRA c Λ q / Real.sqrt (-q.1 / 2)) →
        ∀ p ∈ R,
          (2 * partialU R (partialV R φa) p +
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p =
            partialV R φa p *
              (|Λ| * gammaA c Λ p * (-p.1 / 2) +
                2 * partialU R (fun q => Real.log (dvRA c Λ q)) p)) ∧
          (∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
            2 * partialU R (partialV R φa) p +
                (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p =
              |Λ| * gammaA c Λ p * (-p.1 / 2) * partialV R φa p * e) ∧
          |2 * partialU R (partialV R φa) p +
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| ≤
            C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) := by
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let β := 2 - alphaC c
  have hβ : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  let U₀ := β ^ (1 / β)
  let C₀ := 2 / β + 3 / (c ^ 2 + 2)
  have hU₀ : 0 < U₀ := Real.rpow_pos_of_pos hβ _
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let U₁ := (1 / (2 * C₀)) ^ (1 / (2 - alphaC c))
  have hU₁ : 0 < U₁ := Real.rpow_pos_of_pos (by positivity) _
  let U := min U₀ U₁
  let C := max (2 * C₀) (6 * C₀)
  have hU : 0 < U := lt_min hU₀ hU₁
  have hC : 0 < C := lt_max_iff.mpr (Or.inl (by positivity))
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn θC φa R hθ_sm hθ_tr hdv_eq p hp
  have hid := dvPhiALeadingAsymptotic_faCancellation_identity hc hΛ hθ_sm hθ_tr hdv_eq hp
  have hpU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith [hp.1, huIn.1]
  have hmem : p.1 ≤ RiiX2.curveU |Λ| (c ^ 2) p.2 :=
    ((CompRem183.mem_regionII_iff hΛ hc0 hp.2.2.2).1 hp).2
  have hsmall : |p.1| ^ β ≤ β := by
    have hEq : U₀ ^ β = β := by
      dsimp only [U₀]
      rw [one_div, Real.rpow_inv_rpow hβ.le hβ.ne']
    exact (Real.rpow_le_rpow (abs_nonneg _) (hpU.trans (min_le_left U₀ U₁)) hβ.le).trans_eq hEq
  have hest := Rii153.approxGammaAEstimate_pointwise hL hc0 hc1 hp.2.2.2 hmem hsmall
  let B : ℝ := (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
    |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2
  have hBpos : 0 < B := by
    have hu : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have hv : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
    dsimp [B]
    positivity
  let e₀ := gammaA c Λ p * B - 1
  have he₀ : |e₀| ≤ C₀ * |p.1| ^ (2 - alphaC c) := by
    have hmodel : Rii153.gammaLeadingDenom |Λ| (c ^ 2) p.1 p.2 = B := by
      dsimp [Rii153.gammaLeadingDenom, B]
      rw [Real.rpow_neg (abs_nonneg p.1)]
      ring
    rw [hmodel, ← Mixed204.gammaA_eq_rii hΛ.ne hc0 hp.2.2.2] at hest
    exact hest
  have hgam_eq : gammaA c Λ p = B⁻¹ * (1 + e₀) := by
    dsimp [e₀]
    field_simp [hBpos.ne']
    ring
  have hlog := partialU_log_dvRA hc hΛ hp
  refine ⟨hid, ?_, ?_⟩
  · have he₀_small : |e₀| ≤ 1 / 2 := by
      have h1 : |p.1| ^ (2 - alphaC c) ≤ U₁ ^ (2 - alphaC c) :=
        Real.rpow_le_rpow (abs_nonneg _) (hpU.trans (min_le_right _ _)) hβ.le
      have h2 : U₁ ^ (2 - alphaC c) = 1 / (2 * C₀) := by
        dsimp [U₁]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
      calc
        |e₀| ≤ C₀ * |p.1| ^ (2 - alphaC c) := he₀
        _ ≤ C₀ * (1 / (2 * C₀)) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hC₀.le
        _ = 1 / 2 := by field_simp [hC₀.ne']
    have h1e₀ : 1 / 2 ≤ 1 + e₀ := by linarith [(abs_le.mp he₀_small).1]
    have hsum : |Λ| * gammaA c Λ p * (-p.1 / 2) +
        2 * partialU R (fun q => Real.log (dvRA c Λ q)) p =
        |Λ| * gammaA c Λ p * (-p.1 / 2) * (e₀ / (1 + e₀)) := by
      rw [hlog]
      change |Λ| * gammaA c Λ p * (-p.1 / 2) + -(|Λ| * (-p.1 / 2) / B) =
        |Λ| * gammaA c Λ p * (-p.1 / 2) * (e₀ / (1 + e₀))
      have hB_inv : B⁻¹ = gammaA c Λ p / (1 + e₀) := by
        rw [hgam_eq]
        field_simp [hBpos.ne', (by linarith : 1 + e₀ ≠ 0)]
      rw [div_eq_mul_inv (|Λ| * (-p.1 / 2)) B, hB_inv]
      field_simp [(by linarith : 1 + e₀ ≠ 0)]
      ring
    refine ⟨e₀ / (1 + e₀), ?_, ?_⟩
    · rw [abs_div, abs_of_pos (by linarith : 0 < 1 + e₀)]
      have hdiv : |e₀| / (1 + e₀) ≤ 2 * |e₀| := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg e₀]
      calc
        |e₀| / (1 + e₀) ≤ 2 * |e₀| := hdiv
        _ ≤ 2 * (C₀ * |p.1| ^ (2 - alphaC c)) := by gcongr
        _ = (2 * C₀) * |p.1| ^ (2 - alphaC c) := by ring
        _ ≤ C * |p.1| ^ (2 - alphaC c) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · rw [hid, hsum]
      ring
  · have hdiff : |Λ| * gammaA c Λ p * (-p.1 / 2) +
        2 * partialU R (fun q => Real.log (dvRA c Λ q)) p =
        |Λ| * (-p.1 / 2) * B⁻¹ * e₀ := by
      rw [hlog]
      change |Λ| * gammaA c Λ p * (-p.1 / 2) + -(|Λ| * (-p.1 / 2) / B) =
        |Λ| * (-p.1 / 2) * B⁻¹ * e₀
      rw [hgam_eq]
      ring
    have hB_lo : |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 ≤ B := by
      have : 0 ≤ (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) := by
        positivity
      dsimp [B]
      linarith
    have huabs : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have hupos : 0 < -p.1 / 2 := by linarith [hp.2.1]
    have hBinv_le : |Λ| * (-p.1 / 2) * B⁻¹ ≤ 2 * (c ^ 2 + 2) * |p.1|⁻¹ := by
      have hterm : 0 < |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2 := by positivity
      have hinv : B⁻¹ ≤ (|Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ :=
        inv_anti₀ hterm hB_lo
      have h1 : |Λ| * (-p.1 / 2) * B⁻¹ ≤
          |Λ| * (-p.1 / 2) * (|Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      have h2 : |Λ| * (-p.1 / 2) * (|Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ =
          2 * (c ^ 2 + 2) * |p.1|⁻¹ := by
        rw [show -p.1 = |p.1| by rw [abs_of_neg hp.2.1]]
        field_simp [hL.ne', huabs.ne']
        ring
      exact h1.trans_eq h2
    have h6 : 2 * (c ^ 2 + 2) ≤ 6 := by linarith
    have hpow : |p.1|⁻¹ * |p.1| ^ (2 - alphaC c) = |p.1| ^ (1 - alphaC c) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add huabs]
      congr 1
      ring
    rw [hid, hdiff, abs_mul]
    have hnonneg : 0 ≤ |Λ| * (-p.1 / 2) * B⁻¹ := by positivity
    calc
      |partialV R φa p| * |(|Λ| * (-p.1 / 2) * B⁻¹ * e₀)|
        = (|Λ| * (-p.1 / 2) * B⁻¹) * |e₀| * |partialV R φa p| := by
          rw [abs_mul, abs_of_nonneg hnonneg]; ring
      _ ≤ (2 * (c ^ 2 + 2) * |p.1|⁻¹) * (C₀ * |p.1| ^ (2 - alphaC c)) * |partialV R φa p| := by
          gcongr
      _ ≤ (6 * |p.1|⁻¹) * (C₀ * |p.1| ^ (2 - alphaC c)) * |partialV R φa p| := by
          gcongr
      _ = (6 * C₀) * ((|p.1|⁻¹ * |p.1| ^ (2 - alphaC c)) * |partialV R φa p|) := by ring
      _ = (6 * C₀) * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) := by rw [hpow]
      _ ≤ C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end CriticalCollapse.NonColl
