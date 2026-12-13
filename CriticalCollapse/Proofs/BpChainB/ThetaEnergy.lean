module

public import CriticalCollapse.Proofs.BpChainB.Constants
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-a#absorption,:
Cauchy-Schwarz for the continuous outgoing cone traces, including zero height. -/
theorem interval_cross_energy {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, |f t| *|g t|)^2 ≤ (∫ t in a..b, f t^2)*(∫ t in a..b, g t^2) := by
  have hfi : IntervalIntegrable (fun t => f t^2) volume a b := (hf.pow 2).intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable (fun t => g t^2) volume a b := (hg.pow 2).intervalIntegrable_of_Icc hab
  have hci : IntervalIntegrable (fun t => |f t| * |g t|) volume a b := (hf.abs.mul hg.abs).intervalIntegrable_of_Icc hab
  have hquad : ∀ x : ℝ, 0 ≤ (∫ t in a..b, f t^2)*(x*x) +
      (-2*(∫ t in a..b, |f t| *|g t|))*x + (∫ t in a..b, g t^2) := by
    intro x
    have hi := intervalIntegral.integral_nonneg (μ := volume) hab
      (fun t (_ht : t ∈ Icc a b) => sq_nonneg (x*|f t|-|g t|))
    have he : (fun t => (x*|f t|-|g t|)^2) =
        (fun t => x^2*f t^2-(2*x)*(|f t| *|g t|)+g t^2) := by
      funext t
      calc
        _ = x^2*|f t|^2-(2*x)*(|f t| *|g t|)+|g t|^2 := by ring
        _ = _ := by rw [sq_abs,sq_abs]
    rw [he,intervalIntegral.integral_add ((hfi.const_mul (x^2)).sub (hci.const_mul (2*x))) hgi,
      intervalIntegral.integral_sub (hfi.const_mul (x^2)) (hci.const_mul (2*x)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
    nlinarith only [hi]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith only [hd]

/-- BP-PERT-a#absorption,:
the exact pointwise theta-energy comparison used before integration. -/
theorem theta_energy_integrand_le {tl t0 vl v0 e d : ℝ}
    (hvl : 0 ≤ vl) (hve : vl ≤ e/2) (hd : |vl-v0| ≤ d) :
    |tl^2*vl-t0^2*v0| ≤ t0^2*d+e*|t0| *|tl-t0|+(e/2)*(tl-t0)^2 := by
  have he : tl^2*vl-t0^2*v0 = t0^2*(vl-v0)+(2*t0*(tl-t0)+(tl-t0)^2)*vl := by ring
  have hc : |2*t0*(tl-t0)+(tl-t0)^2| ≤ 2*|t0| *|tl-t0|+(tl-t0)^2 := by
    have hh := abs_add_le (2*t0*(tl-t0)) ((tl-t0)^2)
    simpa only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_nonneg (sq_nonneg (tl-t0))] using hh
  rw [he]
  calc
    _ ≤ |t0^2*(vl-v0)|+|(2*t0*(tl-t0)+(tl-t0)^2)*vl| := abs_add_le _ _
    _ = t0^2*|vl-v0|+|2*t0*(tl-t0)+(tl-t0)^2| *vl := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hvl]
    _ ≤ t0^2*d+(2*|t0| *|tl-t0|+(tl-t0)^2)*(e/2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
        (mul_le_mul hc hve hvl (by positivity))
    _ = _ := by ring

/-- BP-PERT-a#absorption (3.1),:
the complete outgoing energy estimate with the source numerical coefficients.
The two energy hypotheses are exactly BG3 and H2 on this slice; d bounds
the outgoing derivative difference on the slice. This is an analytic helper,
not a full-node export with a fragmented predecessor hypothesis. -/
theorem theta_energy_bound (p : ℕ) {L u gamma lam b v d : ℝ}
    (hL : 0 ≤ L) (hgamma : 0 ≤ gamma) (hv : 0 ≤ v)
    {tl t0 vl v0 : ℝ → ℝ}
    (htl : ContinuousOn tl (Icc 0 v)) (ht0 : ContinuousOn t0 (Icc 0 v))
    (hvlc : ContinuousOn vl (Icc 0 v)) (hv0c : ContinuousOn v0 (Icc 0 v))
    (hvl : ∀ t ∈ Icc 0 v, 0 ≤ vl t ∧ vl t ≤ (1/2)*Real.exp (-b))
    (hd : ∀ t ∈ Icc 0 v, |vl t-v0 t| ≤ d)
    (hBG3 : (∫ t in (0 : ℝ)..v, t0 t^2) ≤ 40000*L*v*|u| *gamma)
    (hH2 : (∫ t in (0 : ℝ)..v, (tl t-t0 t)^2) ≤
      100*lam^2*v^(2*p+1)*Real.exp (2*b)) :
    (∫ t in (0 : ℝ)..v, |tl t^2*vl t-t0 t^2*v0 t|) ≤
      40000*L*v*|u| *gamma*d +
      2000*Real.sqrt L*|lam| *v^(p+1)*Real.sqrt (|u| *gamma) +
      50*lam^2*v^(2*p+1)*Real.exp b := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 0 ⟨le_rfl,hv⟩)
  have hdelta : ContinuousOn (fun t => tl t-t0 t) (Icc 0 v) := htl.sub ht0
  have hA0 : 0 ≤ ∫ t in (0 : ℝ)..v, t0 t^2 := intervalIntegral.integral_nonneg hv (fun _ _ => sq_nonneg _)
  have hB0 : 0 ≤ ∫ t in (0 : ℝ)..v, (tl t-t0 t)^2 := intervalIntegral.integral_nonneg hv (fun _ _ => sq_nonneg _)
  have hcs := interval_cross_energy hv ht0 hdelta
  have hAB := mul_le_mul hBG3 hH2 hB0 (by positivity : 0 ≤ 40000*L*v*|u| *gamma)
  have hcross0 : 0 ≤ Real.exp (-b)*(∫ t in (0 : ℝ)..v, |t0 t| *|tl t-t0 t|) :=
    mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hv (fun _ _ => by positivity))
  have he : Real.exp (-b)*Real.exp b = 1 := by rw [← Real.exp_add]; simp
  have he2 : Real.exp (2*b) = (Real.exp b)^2 := by rw [show 2*b = b+b by ring,Real.exp_add,pow_two]
  have hp : v*v^(2*p+1) = (v^(p+1))^2 := by
    rw [← pow_succ',← pow_mul]
    congr 1
    omega
  have heq : Real.exp (-b)^2 * ((40000*L*v*|u| *gamma)*
        (100*lam^2*v^(2*p+1)*Real.exp (2*b))) =
      (2000*Real.sqrt L*|lam| *v^(p+1)*Real.sqrt (|u| *gamma))^2 := by
    rw [he2]
    calc
      _ = 4000000*L*lam^2*(v*v^(2*p+1))*(|u| *gamma)*(Real.exp (-b)*Real.exp b)^2 := by ring
      _ = _ := by
        rw [he,hp]
        simp only [mul_pow,Real.sq_sqrt hL,Real.sq_sqrt (mul_nonneg (abs_nonneg _) hgamma),sq_abs]
        ring
  have hcrossSq := mul_le_mul_of_nonneg_left (hcs.trans hAB) (sq_nonneg (Real.exp (-b)))
  rw [heq] at hcrossSq
  have hcross : Real.exp (-b)*(∫ t in (0 : ℝ)..v, |t0 t| *|tl t-t0 t|) ≤
      2000*Real.sqrt L*|lam| *v^(p+1)*Real.sqrt (|u| *gamma) := by
    apply (sq_le_sq₀ hcross0 (by positivity)).mp
    simpa only [mul_pow] using hcrossSq
  have hlast : (Real.exp (-b)/2)*(∫ t in (0 : ℝ)..v, (tl t-t0 t)^2) ≤
      50*lam^2*v^(2*p+1)*Real.exp b := by
    have hh := mul_le_mul_of_nonneg_left hH2 (show 0 ≤ Real.exp (-b)/2 by positivity)
    calc
      _ ≤ _ := hh
      _ = _ := by
        rw [he2]
        calc
          _ = 50*lam^2*v^(2*p+1)*(Real.exp (-b)*Real.exp b)*Real.exp b := by ring
          _ = _ := by rw [he]; ring
  have hpoint : ∀ t ∈ Icc 0 v, |tl t^2*vl t-t0 t^2*v0 t| ≤
      d*t0 t^2 + Real.exp (-b)*(|t0 t| *|tl t-t0 t|) + (Real.exp (-b)/2)*(tl t-t0 t)^2 := by
    intro t ht
    have hh := theta_energy_integrand_le (tl := tl t) (t0 := t0 t) (e := Real.exp (-b)) (hvl t ht).1
      (by linarith only [(hvl t ht).2]) (hd t ht)
    nlinarith only [hh]
  have hfi : IntervalIntegrable (fun t => t0 t^2) volume 0 v := (ht0.pow 2).intervalIntegrable_of_Icc hv
  have hci : IntervalIntegrable (fun t => |t0 t| * |tl t-t0 t|) volume 0 v := (ht0.abs.mul hdelta.abs).intervalIntegrable_of_Icc hv
  have hdi : IntervalIntegrable (fun t => (tl t-t0 t)^2) volume 0 v := (hdelta.pow 2).intervalIntegrable_of_Icc hv
  have hi := intervalIntegral.integral_mono_on hv
    ((((htl.pow 2).mul hvlc).sub ((ht0.pow 2).mul hv0c)).abs.intervalIntegrable_of_Icc (μ := volume) hv)
    (((hfi.const_mul d).add (hci.const_mul (Real.exp (-b)))).add (hdi.const_mul (Real.exp (-b)/2))) hpoint
  dsimp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply] at hi
  rw [intervalIntegral.integral_add ((hfi.const_mul d).add (hci.const_mul (Real.exp (-b))))
      (hdi.const_mul (Real.exp (-b)/2)),
    intervalIntegral.integral_add (hfi.const_mul d) (hci.const_mul (Real.exp (-b))),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hi
  have hbg := mul_le_mul_of_nonneg_left hBG3 hd0
  nlinarith only [hi,hbg,hcross,hlast]

end CriticalCollapse.BpChainB
