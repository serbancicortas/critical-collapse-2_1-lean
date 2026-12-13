module

public import CriticalCollapse.Proofs.RiiOwnerB.WaveTransport
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise
public import CriticalCollapse.Proofs.O2Chain.ChartConversion

@[expose] public section

namespace CriticalCollapse.Cond.BondiDifference

open Set O2Chain RiiOwnerB

set_option autoImplicit false

private theorem inverseRoot {x r B : ℝ} (hx : 0 < x) (hB : 0 < B) (hr : x/B ≤ r) :
    (Real.sqrt r)⁻¹ ≤ Real.sqrt B * x^(-(1/2 : ℝ)) := by
  have hb := div_pos hx hB
  calc
    _ ≤ (Real.sqrt (x/B))⁻¹ :=
      (inv_le_inv₀ (Real.sqrt_pos.mpr (hb.trans_le hr)) (Real.sqrt_pos.mpr hb)).2
        (Real.sqrt_le_sqrt hr)
    _ = _ := by
      rw [Real.sqrt_div hx.le, inv_div, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Propagate the scalar's uniform first radial size from the matching curve.
The outgoing chart multiplier is constant along each incoming ray. -/
theorem outgoingScalarSize {n a B M A T : ℝ}
    (ha : 0 ≤ a) (hB : 0 < B) (hM : 0 ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    ∃ C > 0, ∀ {Λ m q u b v W : ℝ} {D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 2 Λ D O r φ → 0 < m → v < 0 → 0 < W →
      u ≤ b → b < 0 → W^n * |b|^(-(1/2 : ℝ)) ≤ 1 →
      (∀ t ∈ Icc u b, (t,v) ∈ D) →
      (∀ t ∈ Icc u b, |t|/B ≤ r (t,v) ∧
        |chartVPartial m q D r (t,v)| ≤ M*(|t|^(a+2)+W^(2*n-1)) ∧
        |partialU D φ (t,v)| ≤ A*|t|^(-(1:ℝ))) →
      |Real.sqrt (r (b,v))*chartVPartial m q D φ (b,v)| ≤ T*W^(n-1) →
      |chartVPartial m q D φ (u,v)| ≤ C*(W^(n-1)*|u|^(-(1/2:ℝ))+|u|^(a+1)) := by
  let G := Real.sqrt B * M * A
  let C := 1 + Real.sqrt B*(T+G/(a+3/2)+2*G)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hd : 0 < a+3/2 := by linarith
  have hC : 0 < C := by dsimp [C]; exact add_pos_of_pos_of_nonneg zero_lt_one (by positivity)
  refine ⟨C,hC,?_⟩
  intro Λ m q u b v W D O r φ hsol hm hv hW hub hb hcurve hseg hrows htrace
  let J := 2*m*|v|^q
  let f := fun t : ℝ => (1/(2*Real.sqrt (r (t,v))))*chartVPartial m q D r (t,v)*partialU D φ (t,v)
  have hJ : 0 < J := by dsimp [J]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have ht (t : ℝ) (ht' : t ∈ Icc u b) : 0 < |t| := abs_pos.mpr (ht'.2.trans_lt hb).ne
  have hr (t : ℝ) (ht' : t ∈ Icc u b) : 0 < r (t,v) :=
    (div_pos (ht t ht') hB).trans_le (hrows t ht').1
  have htransport := weightedWave_integral hsol hub hseg hr
  have hweighted : Real.sqrt (r (u,v))*chartVPartial m q D φ (u,v) =
      Real.sqrt (r (b,v))*chartVPartial m q D φ (b,v) - ∫ t in b..u, f t := by
    have hintegrand : f = fun t => J*((1/(2*Real.sqrt (r (t,v)))) *
        partialV D r (t,v)*partialU D φ (t,v)) := by
      funext t
      simp only [f,J,chartVPartial]
      ring
    rw [hintegrand,intervalIntegral.integral_const_mul]
    simp only [chartVPartial]
    change Real.sqrt (r (u,v))*(J*partialV D φ (u,v)) =
      Real.sqrt (r (b,v))*(J*partialV D φ (b,v)) - J*_
    linear_combination J*htransport
  have hbound (t : ℝ) (hti : t ∈ Icc u b) :
      |f t| ≤ G*((-t)^(a+1/2)+W^(2*n-1)*(-t)^(-(3/2:ℝ))) := by
    obtain ⟨hrlo,hrv,hNu⟩ := hrows t hti
    have hx := ht t hti
    have hsqrt := inverseRoot hx hB hrlo
    have hcoef : 1/(2*Real.sqrt (r (t,v))) ≤ Real.sqrt B*|t|^(-(1/2:ℝ)) := by
      have hpos := Real.sqrt_pos.mpr (hr t hti)
      calc
        _ ≤ (Real.sqrt (r (t,v)))⁻¹ := by
          rw [← one_div]; exact one_div_le_one_div_of_le hpos (by linarith)
        _ ≤ _ := hsqrt
    have hpower₁ : |t|^(-(1/2:ℝ))*|t|^(a+2)*|t|^(-(1:ℝ)) = |t|^(a+1/2) := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx]; congr 1; ring
    have hpower₂ : |t|^(-(1/2:ℝ))*|t|^(-(1:ℝ)) = |t|^(-(3/2:ℝ)) := by
      rw [← Real.rpow_add hx]; norm_num
    have hmul := mul_le_mul (mul_le_mul hcoef hrv (abs_nonneg _) (by positivity))
      hNu (abs_nonneg _) (by positivity : 0 ≤ (Real.sqrt B*|t|^(-(1/2:ℝ)))*
        (M*(|t|^(a+2)+W^(2*n-1))))
    rw [show -t = |t| from (abs_of_neg (hti.2.trans_lt hb)).symm]
    calc
      _ = (1/(2*Real.sqrt (r (t,v))))*|chartVPartial m q D r (t,v)| * |partialU D φ (t,v)| := by
        simp only [f,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(2*Real.sqrt (r (t,v))))]
      _ ≤ _ := hmul
      _ = _ := by dsimp only [G]; rw [← hpower₁,← hpower₂]; ring
  have hs := dvPhi_weighted_firstBound hub hb hW ha hT hG (by norm_num : 0 ≤ (1:ℝ))
    hweighted htrace hbound hcurve
  have hsqrt := inverseRoot (ht u ⟨le_rfl,hub⟩) hB (hrows u ⟨le_rfl,hub⟩).1
  have hp := Real.sqrt_pos.mpr (hr u ⟨le_rfl,hub⟩)
  rw [abs_mul,abs_of_pos hp] at hs
  have habs : |chartVPartial m q D φ (u,v)| ≤ (Real.sqrt (r (u,v)))⁻¹ *
      ((T+G/(a+3/2)+2*G)*(W^(n-1)+|u|^(a+3/2))) :=
    (le_inv_mul_iff₀ hp).2 (by simpa only [mul_one, mul_comm (Real.sqrt (r (u,v)))] using hs)
  have hmul := habs.trans (mul_le_mul_of_nonneg_right hsqrt (by positivity))
  have hpow : |u|^(-(1/2:ℝ))*|u|^(a+3/2) = |u|^(a+1) := by
    rw [← Real.rpow_add (ht u ⟨le_rfl,hub⟩)]; congr 1; ring
  calc
    _ ≤ _ := hmul
    _ = (C-1)*(W^(n-1)*|u|^(-(1/2:ℝ))+|u|^(a+1)) := by dsimp only [C]; rw [← hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end CriticalCollapse.Cond.BondiDifference
