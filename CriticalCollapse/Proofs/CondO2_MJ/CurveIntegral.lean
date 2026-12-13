module

public import CriticalCollapse.Proofs.O2Chain.RadiusProduct
public import CriticalCollapse.Proofs.O2Chain.Summability
public import CriticalCollapse.Proofs.O2Chain.WeakBounds

@[expose] public section

namespace CriticalCollapse.Cond.O2MJ

open Set MeasureTheory O2Chain

/-- The curve lapse bound and logarithmic relative error control the change
in the integrated lapse, uniformly in the bootstrap constants. -/
theorem curveIntegralBound {a b α κ B H Λ ε σ : ℝ} {g ge : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (ha : |a| ≤ 1)
    (hκ : κ = (2 - α) / 2) (hκ₀ : 0 < κ) (hκ₁ : κ / 2 ≤ 1)
    (hσ : σ ≤ α) (hB : 0 ≤ B) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hg : ContinuousOn g (Icc a b)) (hge : ContinuousOn ge (Icc a b))
    (hdata : ∀ t ∈ Icc a b, 0 < g t ∧ 0 < ge t ∧
      g t ≤ B * |t| ^ (-σ) ∧
      |Real.log (ge t / g t)| ≤ B * ε * (1 + Real.log (1 / |t|)) ∧
      ε * (1 + Real.log (1 / |t|)) ≤ H) :
    |(∫ t in a..b, |Λ| / 4 * |t| * ge t) - ∫ t in a..b, |Λ| / 4 * |t| * g t| ≤
      (|Λ| / 4 * Real.exp (B * H) * B ^ 2 / (κ / 2) / (3 * κ / 2)) *
        ε * |a| ^ κ := by
  let δ := κ / 2
  let β := 3 * κ / 2
  let A := |Λ| / 4 * Real.exp (B * H) * B ^ 2 / δ
  have hδ : 0 < δ := half_pos hκ₀
  have hβ : 0 < β := by dsimp [β]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcont : ContinuousOn (fun t : ℝ => |Λ| / 4 * |t|) (Icc a b) := (continuousOn_id.abs.const_mul (|Λ| / 4))
  have hi : IntervalIntegrable (fun t => |Λ| / 4 * |t| * g t) volume a b := (hcont.mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hie : IntervalIntegrable (fun t => |Λ| / 4 * |t| * ge t) volume a b := (hcont.mul hge).intervalIntegrable_of_Icc (μ := volume) hab
  let f := fun t : ℝ => |Λ| / 4 * |t| * ge t - |Λ| / 4 * |t| * g t
  rw [← intervalIntegral.integral_sub hie hi]
  change |∫ t in a..b, f t| ≤ _
  have hbound (t : ℝ) (ht : t ∈ Icc a b) :
      |f t| ≤ A * ε * |t| ^ (β - 1) := by
    obtain ⟨htg,htge,hgpow,hlog,hcap⟩ := hdata t ht
    have hx : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hb).ne
    have hx₁ : |t| ≤ 1 := by
      rw [abs_of_neg (ht.2.trans_lt hb)]
      rw [abs_of_neg (hab.trans_lt hb)] at ha
      linarith only [ht.1, ha]
    rw [Real.log_div htge.ne' htg.ne'] at hlog
    have hcap' := hlog.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcap hB)
    have hdiff := o2C2w_radiusDifference (g t) (ge t) (B * H)
      htg htge (mul_nonneg hB hH) hcap'
    have hp : |t| ^ (-σ) * |t| ^ (-δ) * |t| = |t| ^ (1 - σ - δ) := by
      calc
        _ = |t| ^ (-σ + -δ) * |t| ^ (1 : ℝ) := by
          rw [Real.rpow_one, Real.rpow_add hx]
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
    have hell : 0 ≤ 1 + Real.log (1 / |t|) := by
      have h : 1 ≤ 1 / |t| := (le_div_iff₀ hx).mpr (by simpa using hx₁)
      linarith [Real.log_nonneg h]
    dsimp only [f]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |Λ| / 4 * |t|)]
    calc
      _ ≤ |Λ| / 4 * |t| * (Real.exp (B * H) * g t * |Real.log (ge t) - Real.log (g t)|) := by
        gcongr
      _ ≤ |Λ| / 4 * |t| *
          (Real.exp (B * H) * (B * |t| ^ (-σ)) * (B * ε * (1 + Real.log (1 / |t|)))) := by
        gcongr
      _ ≤ |Λ| / 4 * |t| *
          (Real.exp (B * H) * (B * |t| ^ (-σ)) * (B * ε * (δ⁻¹ * |t| ^ (-δ)))) := by
        gcongr
        exact o2C2w_logLoss |t| δ hx hδ hκ₁
      _ = A * ε * |t| ^ (1 - σ - δ) := by
        rw [← hp]
        dsimp [A]
        ring
      _ ≤ A * ε * |t| ^ (β - 1) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by dsimp [β, δ]; linarith)) (mul_nonneg hA hε)
  calc
    _ ≤ ∫ t in a..b, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ A * ε / β * |a| ^ β :=
      o2J2_integralBound hab hb hβ hA hε (hie.sub hi) hbound
    _ ≤ A * ε / β * |a| ^ κ := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (hab.trans_lt hb).ne)
          ha (by dsimp [β]; linarith)) (by positivity)
    _ = _ := by dsimp [A, β, δ]; ring

end CriticalCollapse.Cond.O2MJ
