module

public import CriticalCollapse.Proofs.O2Chain.LogBounds
public import CriticalCollapse.Proofs.O2Chain.WeakBounds
public import CriticalCollapse.Proofs.O2Chain.Summability

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.1, J1): the actual lapse-radius
product difference is controlled by the B3 logarithm, background C0 radius
error, and K3 radius difference. The logarithmic loss and both powers are
calculated, rather than introduced as a product-estimate premise. These
individual source clauses are not complete predecessor hypotheses. -/
theorem o2Mj_radiusProduct (x q θ ε A B D H γ γe r re : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hε : 0 ≤ ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (hγ : 0 < γ) (hγe : 0 < γe)
    (hlog : |Real.log γe - Real.log γ| ≤ A * ε * (1 + Real.log (1 / x)))
    (hcap : ε * (1 + Real.log (1 / x)) ≤ H)
    (hbackground : γ ≤ B * x ^ (-(2 : ℝ)))
    (hr : |r - x / 2| ≤ B * x ^ (q + 2))
    (hδr : |re - r| ≤ D * ε * x ^ (q + 2 - θ)) :
    |γe * (re - x / 2) - γ * (r - x / 2)| ≤
      Real.exp (A * H) * (A * B ^ 2 * θ⁻¹ + B * D) * ε * x ^ (q - θ) := by
  let z := Real.log γe - Real.log γ
  have hz : |z| ≤ A * H := hlog.trans (by nlinarith only [mul_le_mul_of_nonneg_left hcap hA])
  have hge : γe = γ * Real.exp z := by
    dsimp [z]
    rw [Real.exp_sub, Real.exp_log hγe, Real.exp_log hγ]
    field_simp
  have hgeb : γe ≤ γ * Real.exp (A * H) := by
    rw [hge]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self z).trans hz)) hγ.le
  have hdiff : |γe - γ| ≤ γ * Real.exp (A * H) * A * ε * (1 + Real.log (1 / x)) := by
    have hh := o2M2_expDifference z (A * H) (mul_nonneg hA hH) hz
    calc
      _ = γ * |Real.exp z - 1| := by
        rw [hge, show γ * Real.exp z - γ = γ * (Real.exp z - 1) by ring,
          abs_mul, abs_of_pos hγ]
      _ ≤ γ * (Real.exp (A * H) * (A * ε * (1 + Real.log (1 / x)))) := by
        exact mul_le_mul_of_nonneg_left
          (hh.trans (mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le)) hγ.le
      _ = _ := by ring
  have hell := o2C2w_logLoss x θ hx hθ hθ1
  have hell0 : 0 ≤ 1 + Real.log (1 / x) := by
    have hh := Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hx1))
    linarith only [hh]
  have hdiff' : |γe - γ| ≤
      B * x ^ (-2 : ℝ) * Real.exp (A * H) * A * ε * (θ⁻¹ * x ^ (-θ)) := by
    exact hdiff.trans (by gcongr)
  have hge' : γe ≤ B * x ^ (-2 : ℝ) * Real.exp (A * H) :=
    hgeb.trans (mul_le_mul_of_nonneg_right hbackground (Real.exp_pos _).le)
  have htri : |γe * (re - x / 2) - γ * (r - x / 2)| ≤
      |γe - γ| * |r - x / 2| + γe * |re - r| := by
    calc
      _ = |(γe - γ) * (r - x / 2) + γe * (re - r)| := by congr 1; ring
      _ ≤ _ := by
        simpa only [abs_mul, abs_of_pos hγe] using abs_add_le
          ((γe - γ) * (r - x / 2)) (γe * (re - r))
  have hbound := htri.trans (add_le_add
    (mul_le_mul hdiff' hr (abs_nonneg _) (by positivity))
    (mul_le_mul hge' hδr (abs_nonneg _) (by positivity)))
  have hp1 : x ^ (-2 : ℝ) * x ^ (-θ) * x ^ (q + 2) = x ^ (q - θ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have hp2 : x ^ (-2 : ℝ) * x ^ (q + 2 - θ) = x ^ (q - θ) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ _ := hbound
    _ = Real.exp (A * H) * (A * B ^ 2 * θ⁻¹ + B * D) * ε * x ^ (q - θ) := by
      calc
        _ = Real.exp (A * H) * A * B ^ 2 * ε * θ⁻¹ *
            (x ^ (-2 : ℝ) * x ^ (-θ) * x ^ (q + 2)) +
              Real.exp (A * H) * B * D * ε * (x ^ (-2 : ℝ) * x ^ (q + 2 - θ)) := by ring
        _ = _ := by rw [hp1, hp2]; ring

/-- Graph node O2-MJ (RR-O2 §4.1): the two endpoint evaluations
in the exact J1 difference are summable with power `1+q-theta`.
Continuity on the closed negative interval supplies integrability. The
coefficient is fixed before both endpoints and epsilon. -/
theorem o2Mj_firstSourceIntegral {a b q θ ε C : ℝ} {g h : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hgain : 0 < 1 + q - θ)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hg : ContinuousOn g (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hgb : ∀ s ∈ Icc a b, |g s| ≤ C * ε * |s| ^ (q - θ))
    (hhb : ∀ s ∈ Icc a b, |h s| ≤ C * ε * |s| ^ (q - θ)) :
    (∫ s in a..b, |g s - h s|) ≤ 2 * C * ε / (1 + q - θ) * |a| ^ (1 + q - θ) := by
  apply o2J2_integralBound hab hb hgain (by positivity) hε
    ((hg.sub hh).intervalIntegrable_of_Icc hab)
  intro s hs
  have hg' := hgb s hs
  have hh' := hhb s hs
  have ht := (abs_sub (g s) (h s)).trans (add_le_add hg' hh')
  convert ht using 1 <;> (try congr 1) <;> ring

end CriticalCollapse.O2Chain
