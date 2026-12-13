module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import CriticalCollapse.Proofs.P66ExtA.Taylor

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P66-JAC (P66-CLOSE §2.2 Steps 3–4): compute the
first two derivatives of log gamma = omega - log r_V from the actual
background functions, within their closed domain. -/
theorem backgroundLogGamma_derivatives {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {r ω : ℝ → ℝ} (hr : ContDiffOn ℝ 4 r S) (hω : ContDiffOn ℝ 3 ω S)
    (hpos : ∀ v ∈ S, 0 < derivWithin r S v) :
    let l := fun v => ω v - Real.log (derivWithin r S v)
    ContDiffOn ℝ 3 l S ∧ ∀ v ∈ S,
      derivWithin l S v = derivWithin ω S v -
        iteratedDerivWithin 2 r S v / derivWithin r S v ∧
      iteratedDerivWithin 2 l S v = iteratedDerivWithin 2 ω S v -
        iteratedDerivWithin 3 r S v / derivWithin r S v +
          (iteratedDerivWithin 2 r S v / derivWithin r S v)^2 := by
  let l := fun v => ω v - Real.log (derivWithin r S v)
  have hD : ContDiffOn ℝ 3 (derivWithin r S) S := hr.derivWithin hS (by norm_num)
  have hl : ContDiffOn ℝ 3 l S := hω.sub (hD.log (fun v hv => (hpos v hv).ne'))
  have dr (j : ℕ) (hj : j < 4) (v : ℝ) (hv : v ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j r S) (iteratedDerivWithin (j+1) r S v) S v := by
    simpa only [iteratedDerivWithin_succ] using
      (hr.differentiableOn_iteratedDerivWithin
        (show (j : WithTop ℕ∞) < 4 by exact_mod_cast hj) hS v hv).hasDerivWithinAt
  have dω (j : ℕ) (hj : j < 3) (v : ℝ) (hv : v ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j ω S) (iteratedDerivWithin (j+1) ω S v) S v := by
    simpa only [iteratedDerivWithin_succ] using
      (hω.differentiableOn_iteratedDerivWithin
        (show (j : WithTop ℕ∞) < 3 by exact_mod_cast hj) hS v hv).hasDerivWithinAt
  have first (v : ℝ) (hv : v ∈ S) : derivWithin l S v = derivWithin ω S v -
      iteratedDerivWithin 2 r S v / derivWithin r S v := by
    have hd := (dω 0 (by omega) v hv).sub
      ((dr 1 (by omega) v hv).log (by simpa using (hpos v hv).ne'))
    simpa only [l, Pi.sub_def, iteratedDerivWithin_zero, iteratedDerivWithin_one, Nat.reduceAdd]
      using hd.derivWithin (hS v hv)
  refine ⟨hl,?_⟩
  intro v hv
  refine ⟨first v hv,?_⟩
  have hd := (dω 1 (by omega) v hv).sub
    ((dr 2 (by omega) v hv).div (dr 1 (by omega) v hv)
      (by simpa using (hpos v hv).ne'))
  simp only [iteratedDerivWithin_one, Nat.reduceAdd] at hd
  have hld : HasDerivWithinAt (derivWithin l S) (iteratedDerivWithin 2 l S v) S v := by
    have h := (hl.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hS v hv).hasDerivWithinAt
    simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using h
  have hid := hld.congr_of_mem (fun z hz => (first z hz).symm) hv
  have he := (hid.derivWithin (hS v hv)).symm.trans (hd.derivWithin (hS v hv))
  exact he.trans (by field_simp [(hpos v hv).ne']; ring)

/-- Graph node P66-JAC (P66-CLOSE §2.2 Steps 3–4): the background
H8/H12 and positive-slope bounds give the sharp log-gamma input constants
2*A² and 3*A⁴. This is a numerical estimate of the computed derivatives. -/
theorem backgroundLogGamma_bounds {A U t d r₂ r₃ ω₁ ω₂ : ℝ}
    (hA : 1 ≤ A) (hU : 0 < U) (ht : 0 < t)
    (hd : U*t/A ≤ d)
    (hr₂ : |r₂| ≤ A*U*t^2) (hr₃ : |r₃| ≤ A*U*t^3)
    (hω₁ : |ω₁| ≤ A*t) (hω₂ : |ω₂| ≤ A*t^2) :
    |ω₁-r₂/d| ≤ 2*A^2*t ∧ |ω₂-r₃/d+(r₂/d)^2| ≤ 3*A^4*t^2 := by
  have hA0 : 0 < A := by linarith
  have hd0 : 0 < d := (div_pos (mul_pos hU ht) hA0).trans_le hd
  have hA12 : A ≤ A^2 := le_self_pow₀ hA (by norm_num : (2 : ℕ) ≠ 0)
  have hA24 : A^2 ≤ A^4 := pow_le_pow_right₀ hA (by omega)
  have hA14 : A ≤ A^4 := hA12.trans hA24
  have h2 : |r₂/d| ≤ A^2*t := by
    rw [abs_div, abs_of_pos hd0]
    apply (div_le_iff₀ hd0).2
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ A^2*t by positivity)
    have he : A^2*t*(U*t/A) = A*U*t^2 := by field_simp
    rw [he] at hh
    exact hr₂.trans hh
  have h3 : |r₃/d| ≤ A^2*t^2 := by
    rw [abs_div, abs_of_pos hd0]
    apply (div_le_iff₀ hd0).2
    have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ A^2*t^2 by positivity)
    have he : A^2*t^2*(U*t/A) = A*U*t^3 := by field_simp
    rw [he] at hh
    exact hr₃.trans hh
  have h22 : (r₂/d)^2 ≤ A^4*t^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (r₂/d)) h2 2
    rw [sq_abs] at hh
    nlinarith [hh]
  constructor
  · calc
      _ ≤ |ω₁|+|r₂/d| := abs_sub _ _
      _ ≤ A*t+A^2*t := add_le_add hω₁ h2
      _ ≤ 2*A^2*t := by nlinarith
  · calc
      _ ≤ |ω₂-r₃/d|+|(r₂/d)^2| := abs_add_le _ _
      _ ≤ |ω₂|+|r₃/d|+(r₂/d)^2 := by rw [abs_of_nonneg (sq_nonneg (r₂/d))]; gcongr; exact abs_sub _ _
      _ ≤ A*t^2+A^2*t^2+A^4*t^2 := by gcongr
      _ ≤ 3*A^4*t^2 := by nlinarith [sq_nonneg t]

end CriticalCollapse.P66ExtA
