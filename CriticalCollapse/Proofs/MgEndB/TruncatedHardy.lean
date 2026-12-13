module

public import CriticalCollapse.Proofs.Ext.Hardy

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory intervalIntegral

/-- MG-PSIp#gronwall, MASS-GAP L1156: weighted Hardy on a positive
cutoff interval, retaining the explicit inner boundary value. It requires
no centre derivative or uncut energy. -/
theorem psi_truncated_hardy {g g' : ℝ → ℝ} {R p ε : ℝ} (hp : -1 < p)
    (hg : ContinuousOn g (Icc ε R)) (hg' : ContinuousOn g' (Icc ε R))
    (hderiv : ∀ r ∈ Ioo ε R, HasDerivAt g (g' r) r)
    (hε : 0 < ε) (hεR : ε ≤ R) :
    (∫ r in ε..R, g r^2/r^(p+2)) ≤
      (2/(p+1))^2*(∫ r in ε..R, g' r^2/r^p) +
        2/(p+1)*g ε^2*ε^(-(p+1)) := by
  set q := p + 1 with hq_def
  have hq : 0 < q := by linarith
  have hpos : ∀ r ∈ Icc ε R, 0 < r := fun r hr => hε.trans_le hr.1
  set φ : ℝ → ℝ := fun r => g r ^ 2 * r ^ (-q) with hφ
  set φ' : ℝ → ℝ := fun r => 2 * g r * g' r * r ^ (-q) + g r ^ 2 * (-q * r ^ (-q - 1)) with hφ'
  set F : ℝ → ℝ := fun r => g r ^ 2 / r ^ (p + 2) with hF
  set G : ℝ → ℝ := fun r => g' r ^ 2 / r ^ p with hG
  have hrpow_cont : ∀ c : ℝ, ContinuousOn (fun r : ℝ => r ^ c) (Icc ε R) := fun c =>
    continuousOn_id.rpow_const (fun r hr => Or.inl (hpos r hr).ne')
  have hgc : ContinuousOn g (Icc ε R) := hg
  have hg'c : ContinuousOn g' (Icc ε R) := hg'
  have hφc : ContinuousOn φ (Icc ε R) := (hgc.pow 2).mul (hrpow_cont _)
  have hφ'c : ContinuousOn φ' (Icc ε R) :=
    (((continuousOn_const.mul hgc).mul hg'c).mul (hrpow_cont _)).add
      ((hgc.pow 2).mul (continuousOn_const.mul (hrpow_cont _)))
  have hFc : ContinuousOn F (Icc ε R) :=
    (hgc.pow 2).div (hrpow_cont _) (fun r hr => (Real.rpow_pos_of_pos (hpos r hr) _).ne')
  have hGc : ContinuousOn G (Icc ε R) :=
    (hg'c.pow 2).div (hrpow_cont _) (fun r hr => (Real.rpow_pos_of_pos (hpos r hr) _).ne')
  have hφd : ∀ r ∈ Ioo ε R, HasDerivAt φ (φ' r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hε.trans hr.1).ne'
    have h1 := (hderiv r hr).pow 2
    have h2 := Real.hasDerivAt_rpow_const (p := -q) (Or.inl hr0)
    convert h1.mul h2 using 1
    simp only [hφ', Pi.pow_apply]
    push_cast
    ring
  -- FTC on `[ε, R]`
  have hFTC : ∫ r in ε..R, φ' r = φ R - φ ε :=
    integral_eq_sub_of_hasDerivAt_of_le hεR hφc hφd (hφ'c.intervalIntegrable_of_Icc hεR)
  -- pointwise: `(q/2) F + φ' ≤ (2/q) G` on `[ε, R]`
  have hpt : ∀ r ∈ Icc ε R, q / 2 * F r + φ' r ≤ 2 / q * G r := by
    intro r hr
    have hr0 := hpos r hr
    set ρ := r ^ (-q) with hρ
    have hρpos : 0 < ρ := Real.rpow_pos_of_pos hr0 _
    have e1 : r ^ (-q - 1) = ρ / r := Real.rpow_sub_one hr0.ne' _
    have e2 : F r = g r ^ 2 * (ρ / r) := by
      simp only [hF]
      rw [div_eq_mul_inv, ← Real.rpow_neg hr0.le, ← e1]
      congr 2; ring
    have e3 : G r = g' r ^ 2 * (ρ * r) := by
      simp only [hG]
      rw [div_eq_mul_inv, ← Real.rpow_neg hr0.le, hρ, ← Real.rpow_add_one hr0.ne']
      congr 2; ring
    have e4 : φ' r = 2 * g r * g' r * ρ + g r ^ 2 * (-q * (ρ / r)) := by
      simp only [hφ']; rw [e1]
    rw [e2, e3, e4]
    -- reduce to `(q g - 2 r g')² ≥ 0`
    have key : 2 / q * (g' r ^ 2 * (ρ * r)) -
        (q / 2 * (g r ^ 2 * (ρ / r)) + (2 * g r * g' r * ρ + g r ^ 2 * (-q * (ρ / r)))) =
        ρ * (q * g r - 2 * r * g' r) ^ 2 / (2 * q * r) := by
      field_simp; ring
    have : 0 ≤ ρ * (q * g r - 2 * r * g' r) ^ 2 / (2 * q * r) := by positivity
    linarith
  have hint_le : ∫ r in ε..R, (q / 2 * F r + φ' r) ≤ ∫ r in ε..R, 2 / q * G r :=
    intervalIntegral.integral_mono_on hεR
      ((continuousOn_const.mul hFc).add hφ'c |>.intervalIntegrable_of_Icc hεR)
      ((continuousOn_const.mul hGc).intervalIntegrable_of_Icc hεR) hpt
  have hFi : IntervalIntegrable (fun r => q / 2 * F r) volume ε R :=
    (hFc.intervalIntegrable_of_Icc hεR).const_mul _
  rw [intervalIntegral.integral_add hFi
    (hφ'c.intervalIntegrable_of_Icc hεR), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hFTC] at hint_le
  -- boundary terms
  have hφR : 0 ≤ φ R := by
    simp only [hφ]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hε.le.trans hεR) _)
  have h1 : q/2*(∫ r in ε..R, F r) ≤ 2/q*(∫ r in ε..R, G r)+φ ε := by
    linarith only [hint_le,hφR]
  calc
    _ = (2/q)*(q/2*(∫ r in ε..R, F r)) := by field_simp
    _ ≤ (2/q)*(2/q*(∫ r in ε..R, G r)+φ ε) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by dsimp only [q,φ,G]; ring

end CriticalCollapse.MgEndB
