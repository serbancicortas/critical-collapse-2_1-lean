module

public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull

/-- Graph node RM61 (EXTE-CLOSE §6.2, fourth printed row): the
chart-invariant gamma equation used by the zero-edge telescope follows
from the landed log-gamma equation on the frozen solution carrier. -/
theorem rm61_gammaEquation {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : partialV D r p ≠ 0) :
    partialV D (Model2.renormLapse D Ω r) p =
      Model2.renormLapse D Ω r p * r p * (partialV D φ p)^2 / partialV D r p := by
  have hΩ : DifferentiableWithinAt ℝ Ω D p :=
    hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hr := differentiableWithinAt_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp
  have hinv : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := hr.inv hv
  have hmul : DifferentiableWithinAt ℝ (fun q => Ω q * (partialV D r q)⁻¹) D p := by
    fun_prop
  have hg : DifferentiableWithinAt ℝ (Model2.renormLapse D Ω r) D p := by
    change DifferentiableWithinAt ℝ (fun q => Ω q/partialV D r q) D p
    simpa only [div_eq_mul_inv] using hmul
  have hΩ0 := (hsol.2.2.2.2.2.1 p hp).ne'
  have hg0 : Model2.renormLapse D Ω r p ≠ 0 := div_ne_zero hΩ0 hv
  have heq := Ident.pDvLogGamma_fst hsol hp hv
  rw [GT03.partialV_log (hsol.2.1 p hp) hg hg0] at heq
  have hh := congrArg (fun x : ℝ => Model2.renormLapse D Ω r p * x) heq
  field_simp [hg0, hv] at hh ⊢
  nlinarith only [hh]

/-- Graph node RR-64-D (RIIE1-CLOSE §6.2, C-EXP;
RR64D-CLOSE §3.2): the relative Bondi scalar identity has denominator 2r.
It is proved from the actual frozen wave equation and within-domain Schwarz. -/
theorem rr64d_radialNphiIdentity {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hr : r p ≠ 0) (hv : partialV D r p ≠ 0) :
    partialV D (partialU D φ) p / partialV D r p =
      (((-2*partialU D r p)/2) * (partialV D φ p/partialV D r p) -
        partialU D φ p) / (2*r p) := by
  have hphi : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  rw [← partialU_partialV_comm hphi hsol.2.1 hp hpi]
  have heq := (hsol.2.2.2.2.2.2 p hp).1
  field_simp
  nlinarith only [heq]

/-- Graph node RM61 (EXTE-CLOSE §6.2, fourth printed row): the exact
four-term telescoping identity for gamma r phi_V squared / r_V.
It is valid for any nonzero denominators, including the small strip values. -/
theorem rm61_gammaTelescope {g gE r rE p pE d dE : ℝ}
    (hd : d ≠ 0) (hdE : dE ≠ 0) :
    gE*rE*pE^2/dE - g*r*p^2/d =
      (gE-g)*rE*pE^2/dE + g*(rE-r)*pE^2/dE +
      g*r*(pE-p)*(pE+p)/dE + g*r*p^2*(d-dE)/(dE*d) := by
  field_simp
  ring

/-- Graph node RM61 (EXTE-CLOSE §6.2, fourth printed row): all four
telescoping errors are retained when taking absolute values, including the
denominator error. Source estimates still have to bound these terms. -/
theorem rm61_gammaTelescope_bound {g gE r rE p pE d dE : ℝ}
    (hd : d ≠ 0) (hdE : dE ≠ 0) :
    |gE*rE*pE^2/dE - g*r*p^2/d| ≤
      |gE-g| *|rE| *pE^2/|dE| + |g| *|rE-r| *pE^2/|dE| +
      |g| *|r| *|pE-p| *(|pE|+|p|)/|dE| +
      |g| *|r| *p^2*|dE-d| /(|dE| *|d|) := by
  rw [rm61_gammaTelescope hd hdE]
  have hfour (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| := by
    have h1 := abs_add_le a b
    have h2 := abs_add_le (a+b) c
    have h3 := abs_add_le (a+b+c) d
    linarith
  calc
    _ ≤ |(gE-g)*rE*pE^2/dE| + |g*(rE-r)*pE^2/dE| +
        |g*r*(pE-p)*(pE+p)/dE| + |g*r*p^2*(d-dE)/(dE*d)| := by
      exact hfour _ _ _ _
    _ ≤ _ := by
      simp only [abs_mul, abs_div, abs_pow, sq_abs, abs_sub_comm d dE]
      gcongr
      exact abs_add_le _ _

end CriticalCollapse.RrChainE
