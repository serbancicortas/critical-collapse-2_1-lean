module

public import CriticalCollapse.Proofs.Mgi284.Algebra
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory

/-- Graph node `MG-H2#coeff-kappa`: the radial
Cauchy–Schwarz estimate for the source primitive ∫₂s X ∂r w. The inputs are
the improved pointwise bound and the slice consequence of the sup-energy bound.
This is an analytic intermediate; identification with ∂uγ/γ remains separate. -/
theorem mgH2_coefficient_radial_squared {R ρ B E : ℝ} {X wr : ℝ → ℝ}
    (hR : 0 < R) (hρ : 0 < ρ)
    (hX : ContinuousOn X (Icc 0 R)) (hw : ContinuousOn wr (Icc 0 R))
    (hpt : ∀ x ∈ Ioc 0 R, |X x| ≤ B * x ^ (-1 + ρ / 2))
    (hE : (∫ x in (0 : ℝ)..R, x * wr x ^ 2) ≤ E ^ 2) :
    (∫ x in (0 : ℝ)..R, 2 * x * X x * wr x) ^ 2 ≤
      4 * B ^ 2 * R ^ ρ / ρ * E ^ 2 := by
  let A := fun x => x * X x ^ 2
  let C := fun x => x * X x * wr x
  let W := fun x => x * wr x ^ 2
  have hAi : IntervalIntegrable A volume 0 R :=
    (continuousOn_id.mul (hX.pow 2)).intervalIntegrable_of_Icc hR.le
  have hCi : IntervalIntegrable C volume 0 R :=
    ((continuousOn_id.mul hX).mul hw).intervalIntegrable_of_Icc hR.le
  have hWi : IntervalIntegrable W volume 0 R :=
    (continuousOn_id.mul (hw.pow 2)).intervalIntegrable_of_Icc hR.le
  have hAnn : 0 ≤ ∫ x in (0 : ℝ)..R, A x :=
    intervalIntegral.integral_nonneg hR.le (fun x hx => mul_nonneg hx.1 (sq_nonneg _))
  have hWnn : 0 ≤ ∫ x in (0 : ℝ)..R, W x :=
    intervalIntegral.integral_nonneg hR.le (fun x hx => mul_nonneg hx.1 (sq_nonneg _))
  have hcs : (∫ x in (0 : ℝ)..R, C x) ^ 2 ≤
      (∫ x in (0 : ℝ)..R, A x) * ∫ x in (0 : ℝ)..R, W x := by
    have hpoly : ∀ l : ℝ, 0 ≤ (∫ x in (0 : ℝ)..R, A x) * (l * l) +
        (-2 * ∫ x in (0 : ℝ)..R, C x) * l + ∫ x in (0 : ℝ)..R, W x := by
      intro l
      have hi := intervalIntegral.integral_nonneg (μ := volume) hR.le (f := fun x => l ^ 2 * A x - 2 * l * C x + W x)
        (fun x hx => by
          have hh := mul_nonneg hx.1 (sq_nonneg (l * X x - wr x))
          dsimp only [A,C,W]
          nlinarith only [hh])
      rw [intervalIntegral.integral_add ((hAi.const_mul _).sub (hCi.const_mul _)) hWi,
        intervalIntegral.integral_sub (hAi.const_mul _) (hCi.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
      nlinarith only [hi]
    have hd := discrim_le_zero hpoly
    unfold discrim at hd
    nlinarith only [hd]
  have hpi : IntervalIntegrable (fun x : ℝ => x ^ (ρ - 1)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpa : (∫ x in (0 : ℝ)..R, A x) ≤ B ^ 2 * R ^ ρ / ρ := by
    have hh := intervalIntegral.integral_mono_on hR.le hAi (hpi.const_mul (B ^ 2)) (fun x hx => ?_)
    swap
    · dsimp only [A]
      rcases eq_or_lt_of_le hx.1 with hx0 | hx0
      · subst x
        simpa only [zero_mul] using (show 0 ≤ B ^ 2 * (0 : ℝ) ^ (ρ - 1) by positivity)
      · have hxs := pow_le_pow_left₀ (abs_nonneg _) (hpt x ⟨hx0,hx.2⟩) 2
        rw [sq_abs,mul_pow] at hxs
        have hp : x * (x ^ (-1 + ρ / 2)) ^ 2 = x ^ (ρ - 1) := by
          rw [← Real.rpow_natCast (x ^ (-1 + ρ / 2)) 2,← Real.rpow_mul hx0.le]
          calc
            _ = x ^ (1 : ℝ) * x ^ ((-1 + ρ / 2) * 2) := by norm_num only [Nat.cast_ofNat,Real.rpow_one]
            _ = x ^ ((1 : ℝ) + (-1 + ρ / 2) * 2) := (Real.rpow_add hx0 _ _).symm
            _ = _ := by congr 1; ring
        have hhx := mul_le_mul_of_nonneg_left hxs hx0.le
        calc
          _ ≤ x * (B ^ 2 * (x ^ (-1 + ρ / 2)) ^ 2) := hhx
          _ = B ^ 2 * x ^ (ρ - 1) := by rw [← hp]; ring
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (show (-1 : ℝ) < ρ - 1 by linarith))] at hh
    have he : ρ - 1 + 1 = ρ := by ring
    simpa only [he,Real.zero_rpow hρ.ne',sub_zero,mul_div_assoc] using hh
  have hwe : (∫ x in (0 : ℝ)..R, W x) ≤ E ^ 2 := hE
  have hcs' := hcs.trans (mul_le_mul hpa hwe hWnn (by positivity))
  have he : (∫ x in (0 : ℝ)..R, 2 * x * X x * wr x) = 2 * ∫ x in (0 : ℝ)..R, C x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [C]
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hcs' (by norm_num : (0 : ℝ) ≤ 4)
  calc
    _ = 4 * (∫ x in (0 : ℝ)..R, C x) ^ 2 := by ring
    _ ≤ 4 * (B ^ 2 * R ^ ρ / ρ * E ^ 2) := hh
    _ = _ := by ring

/-- Graph node `MG-H2#coeff-kappa`: the exact
source coefficient 4B/(δ sqrt ρ), after multiplication by γ≤2/δ.
The remaining model bridge is the source identity ∂uγ=γ∫₂sX∂r w. -/
theorem mgH2_coefficient_radial {R ρ B E δ gam : ℝ} {X wr : ℝ → ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hB : 0 ≤ B) (hEn : 0 ≤ E) (hδ : 0 < δ)
    (hgam0 : 0 ≤ gam) (hgam : gam ≤ 2 / δ)
    (hX : ContinuousOn X (Icc 0 R)) (hw : ContinuousOn wr (Icc 0 R))
    (hpt : ∀ x ∈ Ioc 0 R, |X x| ≤ B * x ^ (-1 + ρ / 2))
    (hE : (∫ x in (0 : ℝ)..R, x * wr x ^ 2) ≤ E ^ 2) :
    |gam * ∫ x in (0 : ℝ)..R, 2 * x * X x * wr x| ≤
      (4 * B / (δ * Real.sqrt ρ)) * R ^ (ρ / 2) * E := by
  let C := (2 * B / Real.sqrt ρ) * R ^ (ρ / 2) * E
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hpow : (R ^ (ρ / 2)) ^ 2 = R ^ ρ := by
    rw [← Real.rpow_natCast (R ^ (ρ / 2)) 2,← Real.rpow_mul hR.le]
    congr 1
    norm_num
  have hCsq : C ^ 2 = 4 * B ^ 2 * R ^ ρ / ρ * E ^ 2 := by
    dsimp only [C]
    simp only [mul_pow,div_pow,hpow,Real.sq_sqrt hρ.le]
    ring
  have hs := mgH2_coefficient_radial_squared hR hρ hX hw hpt hE
  rw [← hCsq] at hs
  have hAbs : |∫ x in (0 : ℝ)..R, 2 * x * X x * wr x| ≤ C := by
    nlinarith only [hs,sq_abs (∫ x in (0 : ℝ)..R, 2 * x * X x * wr x),hC0,
      abs_nonneg (∫ x in (0 : ℝ)..R, 2 * x * X x * wr x)]
  calc
    _ = gam * |∫ x in (0 : ℝ)..R, 2 * x * X x * wr x| := by rw [abs_mul,abs_of_nonneg hgam0]
    _ ≤ gam * C := mul_le_mul_of_nonneg_left hAbs hgam0
    _ ≤ (2 / δ) * C := mul_le_mul_of_nonneg_right hgam hC0
    _ = _ := by dsimp only [C]; field_simp; ring

end CriticalCollapse.Mgi284
