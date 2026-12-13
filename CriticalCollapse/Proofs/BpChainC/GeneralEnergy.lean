module

public import CriticalCollapse.Proofs.BpChainC.EnergyAlgebra
public import CriticalCollapse.Proofs.BpChainB.InitialData

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set

/-- BP-INST#theta-integral-lower-bound,:
the explicit threshold depends only on p and L, for every integer p >= 2. -/
theorem bpInst_theta_coefficient {p : ℕ} (hp : 2 ≤ p) {L u v : ℝ}
    (hL : 0 < L) (hu : u < 0) (hv : 0 ≤ v) (hvu : v ≤ |u| ^ (1 / p : ℝ))
    (hsmall : |u| ≤ min 1
      ((1 / (8 * Real.exp 2 * (2 * p + 1 : ℝ)) / (40000 * L + 1 / 2))^(5*p))) :
    1 / (8 * Real.exp 2 * (2 * p + 1 : ℝ)) ≤
      1 / (4 * Real.exp 2 * (2 * p + 1 : ℝ)) -
        40000 * L * |u| ^ (1 / (5*p) : ℝ) - v ^ (1 / 3 : ℝ) / 2 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have habs : 0 < |u| := abs_pos.mpr hu.ne
  have hc : (0 : ℝ) < 1 / (8 * Real.exp 2 * (2 * p + 1 : ℝ)) := by positivity
  have hden : 0 < 40000 * L + 1 / 2 := by positivity
  have hpow := Real.rpow_le_rpow (abs_nonneg u) (hsmall.trans (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 1 / (5*p))
  have hroot : ((1 / (8 * Real.exp 2 * (2 * p + 1 : ℝ)) / (40000 * L + 1 / 2))^(5*p)) ^ (1 / (5*p) : ℝ) =
      1 / (8 * Real.exp 2 * (2 * p + 1 : ℝ)) / (40000 * L + 1 / 2) := by
    simpa only [one_div, Nat.cast_mul, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast (div_pos hc hden).le (by omega : 5*p ≠ 0)
  rw [hroot] at hpow
  have hmul := (le_div_iff₀ hden).mp hpow
  have hvpow := Real.rpow_le_rpow hv hvu (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_mul (abs_nonneg u), show (1 / p : ℝ) * (1 / 3) = 1 / (3*p) by ring] at hvpow
  have hcomp := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg u)
    (hsmall.trans (min_le_left _ _)) (by positivity : (0 : ℝ) ≤ 1 / (5*p))
    (show (1 / (5*p) : ℝ) ≤ 1 / (3*p) from
      one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have heq : 1 / (4 * Real.exp 2 * (2 * p + 1 : ℝ)) =
      2 * (1 / (8 * Real.exp 2 * (2 * p + 1 : ℝ))) := by field_simp; ring
  rw [heq]
  linarith [hvpow.trans hcomp]

/-- BP-INST#theta-integral-lower-bound, L.753-755, analytic integration
of the actual main term exp(b_lambda) lambda v^p. This is an analysis helper;
its lapse comparison is discharged by B1 in the source wrapper. -/
theorem theta_main_integral {p : ℕ} {v lam b : ℝ} {bl : ℝ → ℝ}
    (hv : 0 ≤ v) (hbl : ContinuousOn bl (Icc 0 v))
    (hlower : ∀ t ∈ Icc 0 v, b - 1 ≤ bl t) :
    lam^2 * v^(2*p+1) * Real.exp (2*b) / (Real.exp 2 * (2*p+1 : ℝ)) ≤
      ∫ t in (0 : ℝ)..v, (Real.exp (bl t) * (lam * t^p))^2 := by
  have hcont : ContinuousOn (fun t => (Real.exp (bl t) * (lam * t^p))^2) (Icc 0 v) :=
    (hbl.rexp.mul (continuousOn_const.mul (continuousOn_id.pow p))).pow 2
  have hbase : ContinuousOn (fun t : ℝ => Real.exp (2*(b-1)) * (lam*t^p)^2) (Icc 0 v) := by fun_prop
  have hpoint : ∀ t ∈ Icc 0 v,
      Real.exp (2*(b-1)) * (lam*t^p)^2 ≤ (Real.exp (bl t) * (lam*t^p))^2 := by
    intro t ht
    conv_rhs => rw [mul_pow, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    norm_num
    linarith [hlower t ht]
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hv
    (hbase.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv) (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv) hpoint
  rw [intervalIntegral.integral_const_mul, BpChainB.bpPert_initialData_square] at hi
  have he : Real.exp (2*(b-1)) = Real.exp (2*b) / Real.exp 2 := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [he] at hi
  convert hi using 1 <;> push_cast <;> field_simp <;> ring

/-- BP-INST#theta-integral-lower-bound, L.755: the curve identity squared
has exactly the exponent needed to substitute the background energy bound. -/
theorem curve_energy_identity {p : ℕ} {u v lam b gamma : ℝ}
    (hu : u < 0) (hgamma : 0 ≤ gamma)
    (hid : |lam| * v^p = Real.exp (-b) * |u| ^ (1/2 - 1/(10*p) : ℝ) * Real.sqrt gamma) :
    lam^2 * v^(2*p+1) * Real.exp (2*b) * |u| ^ (1/(5*p) : ℝ) =
      v * |u| * gamma := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hs := congrArg (fun x : ℝ => x^2) hid
  simp only [mul_pow, sq_abs, Real.sq_sqrt hgamma] at hs
  rw [← Real.exp_nat_mul, ← Real.rpow_mul_natCast hU.le] at hs
  have hexp : Real.exp (2*(-b)) * Real.exp (2*b) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpowers : |u| ^ ((1/2 - 1/(10*p) : ℝ) * 2) * |u| ^ (1/(5*p) : ℝ) = |u| := by
    rw [← Real.rpow_add hU, show (1/2 - 1/(10*p) : ℝ)*2 + 1/(5*p) = 1 by ring, Real.rpow_one]
  calc
    _ = (lam^2 * (v^p)^2) * Real.exp (2*b) * |u| ^ (1/(5*p) : ℝ) * v := by
      rw [show 2*p+1 = p*2+1 by omega, pow_succ v (p*2), pow_mul]; ring
    _ = _ := by rw [hs]; calc
      _ = (Real.exp (2*(-b)) * Real.exp (2*b)) *
          (|u| ^ ((1/2 - 1/(10*p) : ℝ)*2) * |u| ^ (1/(5*p) : ℝ)) * gamma * v := by ring
      _ = _ := by rw [hexp, hpowers]; ring

/-- BP-INST#theta-integral-lower-bound, L.753-757: all integration steps
for continuous traces. The ordinary helper premises are the main B1 comparison,
B4 and BG3 estimates, rather than claims to be complete predecessor exports. -/
theorem theta_lower_on_segment {p : ℕ} {L u v lam b gamma : ℝ}
    {f g bl : ℝ → ℝ} (hu : u < 0) (hv : 0 ≤ v) (hgamma : 0 ≤ gamma)
    (hf : ContinuousOn f (Icc 0 v)) (hg : ContinuousOn g (Icc 0 v))
    (hbl : ContinuousOn bl (Icc 0 v)) (hlower : ∀ t ∈ Icc 0 v, b-1 ≤ bl t)
    (hrem : (∫ t in (0 : ℝ)..v, |f t-g t-Real.exp (bl t)*(lam*t^p)|^2) ≤
      lam^2 * v^(2*p + 4/3 : ℝ) * Real.exp (2*b))
    (hbg : (∫ t in (0 : ℝ)..v, (g t)^2) ≤ 40000 * L * v * |u| * gamma)
    (hid : |lam| * v^p = Real.exp (-b) * |u| ^ (1/2-1/(10*p) : ℝ) * Real.sqrt gamma) :
    lam^2 * v^(2*p+1) * Real.exp (2*b) *
      (1/(4*Real.exp 2*(2*p+1 : ℝ)) - 40000*L*|u| ^ (1/(5*p) : ℝ) - v^(1/3 : ℝ)/2) ≤
      ∫ t in (0 : ℝ)..v, (f t)^2 := by
  have ha : ContinuousOn (fun t => Real.exp (bl t)*(lam*t^p)) (Icc 0 v) :=
    hbl.rexp.mul (continuousOn_const.mul (continuousOn_id.pow p))
  have htriangle := BpChainC.bpInst_theta_integrated hv f g _ hf hg ha
  have hmain := theta_main_integral (p := p) (lam := lam) hv hbl hlower
  have hcurve := curve_energy_identity hu hgamma hid
  have hpowers : v ^ (2*p + 4/3 : ℝ) = v^(2*p+1) * v^(1/3 : ℝ) := by
    by_cases hz : v = 0
    · subst v; simp [Real.zero_rpow (by positivity : (2*p + 4/3 : ℝ) ≠ 0)]
    · rw [← Real.rpow_natCast, ← Real.rpow_add (lt_of_le_of_ne hv (Ne.symm hz))]
      push_cast
      congr 1
      ring
  have hrem' : (∫ t in (0 : ℝ)..v, |f t-g t-Real.exp (bl t)*(lam*t^p)|^2) ≤
      (lam^2 * v^(2*p+1) * Real.exp (2*b)) * v^(1/3 : ℝ) := by
    rw [hpowers] at hrem
    convert hrem using 1 <;> ring
  apply BpChainC.bpInst_theta_lower_algebra htriangle
  · convert hmain using 1 <;> field_simp <;> ring
  · exact hrem'
  · calc
      _ ≤ 40000 * L * v * |u| * gamma := hbg
      _ = (40000*L) * (v * |u| * gamma) := by ring
      _ = (40000*L) * (lam^2 * v^(2*p+1) * Real.exp (2*b) * |u| ^ (1/(5*p) : ℝ)) := by rw [hcurve]
      _ = _ := by ring

end CriticalCollapse.BpChainC.General
