module

public import CriticalCollapse.Proofs.RiEps.Gamma

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.2, G1): the background logarithmic
comparison and the exact Garfinkle gamma bounds imply the needed logarithmic
size bound. This is an auxiliary estimate, without a predecessor assumption. -/
theorem gammaLogSize_of_garfinkleComparison
    {g gG X s B : ℝ} (hg : 0 < g) (hG : 0 < gG)
    (hX : 1 ≤ X) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hcomp : |Real.log g - Real.log gG| ≤ B)
    (hlo : 2 * (4 : ℝ)^(-2*s) ≤ gG / X^s)
    (hhi : gG / X^s ≤ 2) :
    |Real.log (g/2)| ≤ (B + 2*Real.log 4 + 1) * (1 + Real.log X) ∧
    g ≤ 2 * Real.exp B * X^s := by
  have hx : 0 < X := by linarith
  have hxs : 0 < X^s := Real.rpow_pos_of_pos hx _
  have hB : 0 ≤ B := (abs_nonneg _).trans hcomp
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hl4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hlow : 2 * (4 : ℝ)^(-2*s) * X^s ≤ gG := (le_div_iff₀ hxs).1 hlo
  have hhigh : gG ≤ 2 * X^s := (div_le_iff₀ hxs).1 hhi
  have hl := Real.log_le_log (by positivity : 0 < 2 * (4 : ℝ)^(-2*s) * X^s) hlow
  have hh := Real.log_le_log hG hhigh
  simp only [Real.log_mul (by positivity : (2 : ℝ) ≠ 0)
    (by positivity : (4 : ℝ)^(-2*s) ≠ 0),
    Real.log_mul (by positivity : 2 * (4 : ℝ)^(-2*s) ≠ 0) hxs.ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxs.ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.log_rpow hx] at hl hh
  have hc := abs_le.mp hcomp
  have hlog : |Real.log (g/2)| ≤ B + 2*Real.log 4 + Real.log X := by
    rw [Real.log_div hg.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg hs hlX, mul_le_mul_of_nonneg_right hs1 hl4]
    · nlinarith [mul_le_mul_of_nonneg_right hs1 hlX]
  constructor
  · apply hlog.trans
    nlinarith [mul_nonneg (show 0 ≤ B + 2*Real.log 4 by positivity) hlX]
  · have hlg : Real.log g ≤ Real.log (2 * Real.exp B * X^s) := by
      rw [Real.log_mul (by positivity : 2 * Real.exp B ≠ 0) hxs.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero B),
        Real.log_exp, Real.log_rpow hx]
      linarith
    exact (Real.log_le_log_iff hg (by positivity)).1 hlg

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.3, equation 4.2): the source
remainder bound and epsilon-log cap give both a logarithmic error estimate
and a uniform absolute bound. In particular no boundedness of the power-loss
majorant is assumed. -/
theorem gammaXi_of_remainder
    {g ge X eps B L : ℝ} (hg : 0 < g) (he : 0 < ge)
    (hX : 1 ≤ X) (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hB : 0 ≤ B)
    (hlog : |Real.log (g/2)| ≤ B * (1 + Real.log X))
    (hrem : |Real.log ge - (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log g)| ≤ B*eps)
    (hcap : eps * Real.log X ≤ L) :
    |Real.log ge - Real.log g| ≤ (3*B)*eps*(1 + Real.log X) ∧
    |Real.log ge - Real.log g| ≤ (3*B)*(1 + L) := by
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hf0 : 0 ≤ eps*(2-eps) := mul_nonneg he0 (by linarith)
  have hf2 : eps*(2-eps) ≤ 2*eps := by nlinarith
  have hident := (gamma_log_conversion (eps := eps) hg he).1
  have hXi : |Real.log ge - Real.log g| ≤ (3*B)*eps*(1 + Real.log X) := by
    rw [hident]
    calc
      _ ≤ |Real.log ge - (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log g)| +
          |eps*(2-eps)*Real.log (g/2)| := abs_sub _ _
      _ ≤ B*eps + (2*eps)*(B*(1 + Real.log X)) := by
        rw [abs_mul, abs_of_nonneg hf0]
        exact add_le_add hrem (mul_le_mul hf2 hlog (abs_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hB he0) hlX]
  refine ⟨hXi, hXi.trans ?_⟩
  have hscale : eps * (1 + Real.log X) ≤ 1 + L := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hscale (show 0 ≤ 3*B by positivity)]

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.3, differentiated equation 4.1):
derive the Xi derivative from the actual logarithmic remainder by the frozen
within-domain calculus. -/
theorem gammaXi_partialV_of_remainder
    {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p)
    (dg : DifferentiableWithinAt ℝ g D p) (de : DifferentiableWithinAt ℝ ge D p)
    (hg : 0 < g p) (he : 0 < ge p)
    {eps B V : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (_hB : 0 ≤ B) (_hV : 0 < V)
    (hlogv : |partialV D (fun q => Real.log (g q)) p| ≤ B/V)
    (hremv : |partialV D (fun q => Real.log (ge q) -
      (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g q))) p| ≤ B*eps/V) :
    partialV D (fun q => Real.log (ge q) - Real.log (g q)) p =
      partialV D (fun q => Real.log (ge q) -
        (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g q))) p -
      eps*(2-eps)*partialV D (fun q => Real.log (g q)) p ∧
    |partialV D (fun q => Real.log (ge q) - Real.log (g q)) p| ≤ 3*B*eps/V := by
  have dlg := dg.log hg.ne'
  have dle := de.log he.ne'
  have did : partialV D (fun q => Real.log (ge q) - Real.log (g q)) p =
      partialV D (fun q => Real.log (ge q) -
        (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g q))) p -
      eps*(2-eps)*partialV D (fun q => Real.log (g q)) p := by
    rw [partialV_sub hD dle dlg,
      partialV_sub (g := fun q => eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g q))
        hD dle ((differentiableWithinAt_const (eps*(2-eps)*Real.log 2)).add
        (dlg.const_mul ((1-eps)^2))),
      partialV_add (f := fun _ => eps*(2-eps)*Real.log 2)
        (g := fun q => (1-eps)^2*Real.log (g q))
        hD (differentiableWithinAt_const (eps*(2-eps)*Real.log 2))
        (dlg.const_mul ((1-eps)^2)),
      GT03.partialV_const_mul _ hD dlg]
    have hz : partialV D (fun _ => eps*(2-eps)*Real.log 2) p = 0 := by
      simp [partialV]
    rw [hz]
    ring
  refine ⟨did, ?_⟩
  rw [did]
  calc
    _ ≤ |partialV D (fun q => Real.log (ge q) -
        (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g q))) p| +
        |eps*(2-eps)*partialV D (fun q => Real.log (g q)) p| := abs_sub _ _
    _ ≤ B*eps/V + (2*eps)*(B/V) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg he0 (by linarith) : 0 ≤ eps*(2-eps))]
      exact add_le_add hremv (mul_le_mul (by nlinarith : eps*(2-eps) ≤ 2*eps)
        hlogv (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.2–4.3): uniform analytic conversion
from the source remainder, its first v derivative, and the background facts.
The positive constant is chosen before all fields, domains, points, epsilon
and theta. This auxiliary theorem does not replace the full graph suppliers. -/
theorem gammaDifference_zero_one_uniform (B L : ℝ) (hB : 0 < B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ} {p : ℝ × ℝ},
      UniqueDiffWithinAt ℝ D p →
      DifferentiableWithinAt ℝ g D p → DifferentiableWithinAt ℝ ge D p →
      0 < g p → 0 < ge p →
      ∀ {X V U a s theta eps : ℝ},
      1 ≤ X → 0 < V → 0 < U → U ≤ 1 → 0 ≤ a →
      0 < theta → 4*theta ≤ 1 → 0 ≤ eps → eps ≤ 1 →
      |g p| ≤ B*X^s → |partialV D g p| ≤ B*X^s/V →
      |Real.log (g p/2)| ≤ B*(1 + Real.log X) →
      |partialV D (fun q => Real.log (g q)) p| ≤ B/V →
      |Real.log (ge p) - (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g p))| ≤
        B*eps*U^a →
      |partialV D (fun q => Real.log (ge q) -
        (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g q))) p| ≤ B*eps/V →
      eps*Real.log X ≤ L →
      |ge p - g p| ≤ C*theta⁻¹*eps*X^(s+4*theta) ∧
      |partialV D (fun q => ge q-g q) p| ≤ C*theta⁻¹*eps*V⁻¹*X^(s+4*theta) := by
  let C := 18*B^2*Real.exp (3*B*(1+L))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D g ge p hD dg de hg he X V U a s theta eps hX hV hU hU1 ha
    ht ht1 he0 he1 hgamma hgammav hlog hlogv hrem hremv hcap
  have hUa : U^a ≤ 1 := Real.rpow_le_one hU.le hU1 ha
  have hr : |Real.log (ge p) -
      (eps*(2-eps)*Real.log 2 + (1-eps)^2*Real.log (g p))| ≤ B*eps :=
    hrem.trans (by nlinarith [mul_le_mul_of_nonneg_left hUa (mul_nonneg hB.le he0)])
  have hXi := gammaXi_of_remainder hg he hX he0 he1 hB.le hlog hr hcap
  have hXiv := (gammaXi_partialV_of_remainder hD dg de hg he he0 he1 hB.le hV hlogv hremv).2
  have hbg : |g p| ≤ (3*B)*X^s := hgamma.trans (by nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ X) s])
  have hbgv : |partialV D g p| ≤ (3*B)*X^s/V := hgammav.trans (by
    apply div_le_div_of_nonneg_right _ hV.le
    nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ X) s])
  have h := gammaDifference_zero_one_of_logBounds hD dg de hg he hX hV
    (by positivity : 0 < 4*theta) ht1 he0 (by positivity : 0 ≤ 3*B)
    hbg hbgv hXi.1 hXi.2 hXiv
  have hinv : (4*theta)⁻¹ ≤ theta⁻¹ :=
    (inv_le_inv₀ (by positivity : 0 < 4*theta) ht).2 (by linarith)
  constructor
  · calc
      _ ≤ (3*B)^2*Real.exp (3*B*(1+L))*eps*(4*theta)⁻¹*X^(s+4*theta) := h.1
      _ ≤ (3*B)^2*Real.exp (3*B*(1+L))*eps*theta⁻¹*X^(s+4*theta) := by gcongr
      _ ≤ C*theta⁻¹*eps*X^(s+4*theta) := by
        dsimp [C]
        have hh : 0 ≤ B^2*Real.exp (3*B*(1+L))*eps*theta⁻¹*X^(s+4*theta) := by positivity
        nlinarith
  · calc
      _ ≤ 2*(3*B)^2*Real.exp (3*B*(1+L))*eps*(4*theta)⁻¹*V⁻¹*X^(s+4*theta) := h.2
      _ ≤ 2*(3*B)^2*Real.exp (3*B*(1+L))*eps*theta⁻¹*V⁻¹*X^(s+4*theta) := by gcongr
      _ = C*theta⁻¹*eps*V⁻¹*X^(s+4*theta) := by dsimp [C]; ring

end CriticalCollapse.RiEps
