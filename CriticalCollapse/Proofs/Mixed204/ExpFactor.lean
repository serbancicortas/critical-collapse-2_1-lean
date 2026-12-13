module

public import Mathlib
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Proofs.Rii153.GammaSmooth
public import CriticalCollapse.Proofs.CompRem183.Root

@[expose] public section

namespace CriticalCollapse.Mixed204

open Set MeasureTheory RiiX2

/-- The frozen parametrization `u_𝒞 = uCurve c Λ` (arXiv v1 L.1361–1362) agrees with the landed
inverse curve `curveU |Λ| c²` of RII-MAIN-GAPS §0 L.16, for `v < 0`. -/
theorem uCurve_eq_curveU {c Λ v : ℝ} (hΛ : Λ ≠ 0) (hc : 0 < c ^ 2) (hv : v < 0) :
    uCurve c Λ v = curveU |Λ| (c ^ 2) v := by
  have hL : 0 < |Λ| := abs_pos.mpr hΛ
  have ha : 0 < |v| := abs_pos.mpr hv.ne
  set q := c ^ 2 with hq
  have hq2 : 0 < q + 2 := by linarith
  have h4 : (0 : ℝ) < 4 := by norm_num
  unfold uCurve curveU curveK
  congr 1
  rw [Real.div_rpow ha.le (mul_nonneg (Real.rpow_nonneg h4.le _) (Real.rpow_nonneg hL.le _)),
    Real.mul_rpow (Real.rpow_nonneg h4.le _) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul h4.le, ← Real.rpow_mul hL.le]
  have hα : q + alphaC c = q * (q + 2) := by unfold alphaC; rw [← hq]; ring
  have e1 : -(q * zC c) / (q + alphaC c) = -((-2 - 1 / (2 * q)) * (1 / (q + 2))) := by
    rw [hα]; unfold zC; rw [← hq]; field_simp
  have e2 : -1 / (q + alphaC c) = -(1 / q * (1 / (q + 2))) := by
    rw [hα]; field_simp
  have e3 : q / (q + alphaC c) = 1 / (q + 2) := by
    rw [hα]; field_simp
  rw [e1, e2, e3, Real.rpow_neg h4.le, Real.rpow_neg hL.le]
  field_simp

/-- The frozen approximate lapse `gammaA c Λ` (arXiv v1 L.1432–1434) agrees with the landed
carrier `Rii153.gammaA |Λ| c²` on `v < 0`. -/
theorem gammaA_eq_rii {c Λ u v : ℝ} (hΛ : Λ ≠ 0) (hc : 0 < c ^ 2) (hv : v < 0) :
    gammaA c Λ (u, v) = Rii153.gammaA |Λ| (c ^ 2) (u, v) := by
  simp only [gammaA, Rii153.gammaA, uCurve_eq_curveU hΛ hc hv, alphaC, regionAlpha]

/-- Elementary comparison used for the relative error. -/
theorem relErr_bounds {y w R E : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w) (hE : 1 ≤ E)
    (h1 : 1 + y ≤ R) (h2 : R ≤ 1 + y * E) :
    (1 + y + w) / R - 1 ≤ w ∧ -(E - 1) ≤ (1 + y + w) / R - 1 ∧ -1 < (1 + y + w) / R - 1 := by
  have hR : 0 < R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hR]; nlinarith
  · rw [le_sub_iff_add_le, le_div_iff₀ hR]
    rcases le_or_gt E 2 with hE2 | hE2
    · nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 - E),
        mul_nonneg hy (sq_nonneg (E - 1))]
    · nlinarith
  · have : 0 < (1 + y + w) / R := div_pos (by linarith) hR
    linarith

/-- `min(e^x - 1, 1) ≤ 3x` in the form used below. -/
theorem exp_sub_one_or_one {x e : ℝ} (hx : 0 ≤ x) (h1 : -(Real.exp x - 1) ≤ e) (h2 : -1 < e) :
    -(3 * x) ≤ e := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx]; exact hx1)
    rw [abs_of_nonneg hx] at this
    have h0 := (abs_le.mp this).2
    linarith
  · linarith

/-- Slice computation behind the exponential factor (arXiv v1 L.1516–1517), in the landed
carriers: `q = c²`, `s = u_𝒞(v)`, `β = 2 - α`. The exponent integrates exactly through the
logarithmic-derivative identity, and the relative error against `2(∂_v r)_a` is `O(|u|^β)`. -/
theorem expFactor_slice {Λ q v u : ℝ} (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (hu : u ≤ curveU |Λ| q v) :
    ∃ e : ℝ, |e| ≤ (1 / (q + 2) + 3 / (2 - regionAlpha q)) * |u| ^ (2 - regionAlpha q) ∧
      Real.exp (∫ t in curveU |Λ| q v..u, |Λ| / 4 * |t| * Rii153.gammaA |Λ| q (t, v)) =
        1 / (2 * (1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * q - 1 / 2) * (|Λ| / (q + 2)) * |v| ^ (-q) *
          |u| ^ (q + 2))) * (1 + e) := by
  set L := |Λ| with hLdef
  have hL : 0 < L := abs_pos.mpr hΛ.ne
  set s := curveU L q v with hsdef
  have hs : s < 0 := curveU_neg hL hv
  set β := 2 - regionAlpha q with hβdef
  have hβ : 0 < β := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  have hun : u < 0 := hu.trans_lt hs
  set G := sourceG L q (fun _ => 0) v with hGdef
  have hGpos : ∀ t ≤ s, 0 < G t := fun t ht => riiR42b_sourceG_pos hL hq hv ht
  have hIcc : uIcc s u = Icc u s := uIcc_of_ge hu
  -- the exponent integrates exactly
  have hlog : ∀ t ∈ uIcc s u, HasDerivAt (fun t => Real.log (G t))
      (Λ / 4 * Rii153.gammaA L q (t, v) * |t|) t := by
    intro t ht
    rw [hIcc] at ht
    exact Rii153.approxGammaA_logDerivative hΛ hq hq1 hv ht.2
  have hcont : ContinuousOn (fun t => Λ / 4 * Rii153.gammaA L q (t, v) * |t|) (uIcc s u) := by
    have hsm := (Rii153.riiGa_smooth hL hq hq1).continuousOn
    have hmap : MapsTo (fun t : ℝ => (t, v)) (uIcc s u)
        {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ curveU L q p.2} := by
      intro t ht
      rw [hIcc] at ht
      exact ⟨ht.2.trans_lt hs, hv, ht.2⟩
    exact (continuousOn_const.mul (hsm.comp (Continuous.continuousOn (by fun_prop)) hmap)).mul
      continuous_abs.continuousOn
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog hcont.intervalIntegrable
  have hint : (∫ t in s..u, L / 4 * |t| * Rii153.gammaA L q (t, v)) =
      Real.log (G s) - Real.log (G u) := by
    have : (fun t => L / 4 * |t| * Rii153.gammaA L q (t, v)) =
        fun t => -(Λ / 4 * Rii153.gammaA L q (t, v) * |t|) := by
      funext t; rw [hLdef, abs_of_neg hΛ]; ring
    rw [this, intervalIntegral.integral_neg, hFTC]; ring
  have hexp : Real.exp (∫ t in s..u, L / 4 * |t| * Rii153.gammaA L q (t, v)) = G s / G u := by
    rw [hint, Real.exp_sub, Real.exp_log (hGpos s le_rfl), Real.exp_log (hGpos u hu)]
  -- explicit form of G
  set k : ℝ → ℝ := fun t => |t| ^ (q + 1) * Real.exp (|t| ^ β / β) with hkdef
  have hGt : ∀ t, G t = (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q * Real.exp (|s| ^ β / β) -
      L / 4 * ∫ x in s..t, k x := by
    intro t
    simp only [hGdef, sourceG, solutionKernel, errorPrimitive, intervalIntegral.integral_zero,
      add_zero, hkdef, hβdef, hsdef]
  have hGs : G s = (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q * Real.exp (|s| ^ β / β) := by
    rw [hGt, intervalIntegral.integral_same]; ring
  set I1 := ∫ x in u..s, k x with hI1
  have hGu : G u = G s + L / 4 * I1 := by
    rw [hGt u, hGs, hI1, intervalIntegral.integral_symm]; ring
  -- the comparison integral
  set P0 := ∫ x in u..s, |x| ^ (q + 1) with hP0
  have hP0eq : P0 = (|u| ^ (q + 2) - |s| ^ (q + 2)) / (q + 2) := by
    have h1 : P0 = ∫ x in u..s, (-x) ^ (q + 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu] at hx
      simp only [abs_of_neg (hx.2.trans_lt hs)]
    rw [h1, intervalIntegral.integral_comp_neg (fun x => x ^ (q + 1)),
      integral_rpow (Or.inl (by linarith)), abs_of_neg hun, abs_of_neg hs]
    ring_nf
  have habs : ∀ x ∈ Icc u s, |s| ≤ |x| ∧ |x| ≤ |u| := by
    intro x hx
    have hx0 : x < 0 := hx.2.trans_lt hs
    rw [abs_of_neg hx0, abs_of_neg hs, abs_of_neg hun]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hpc : Continuous fun x : ℝ => |x| ^ (q + 1) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ q + 1)).comp continuous_abs
  have hkc : Continuous k :=
    hpc.mul ((((Real.continuous_rpow_const hβ.le).comp continuous_abs).div_const _).rexp)
  set Es := Real.exp (|s| ^ β / β) with hEs
  set Eu := Real.exp (|u| ^ β / β) with hEu
  have hEs1 : 1 ≤ Es := Real.one_le_exp (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hβ.le)
  have hlow : Es * P0 ≤ I1 := by
    rw [hP0, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hu ((continuous_const.mul hpc).intervalIntegrable _ _)
      (hkc.intervalIntegrable _ _)
    intro x hx
    show Es * |x| ^ (q + 1) ≤ |x| ^ (q + 1) * Real.exp (|x| ^ β / β)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (abs_nonneg _) _)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (habs x hx).1 hβ.le) hβ.le)
  have hupp : I1 ≤ Eu * P0 := by
    rw [hP0, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hu (hkc.intervalIntegrable _ _)
      ((continuous_const.mul hpc).intervalIntegrable _ _)
    intro x hx
    show |x| ^ (q + 1) * Real.exp (|x| ^ β / β) ≤ Eu * |x| ^ (q + 1)
    rw [mul_comm Eu]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (abs_nonneg _) _)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (habs x hx).2 hβ.le) hβ.le)
  have hsu : |s| ≤ |u| := (habs u ⟨le_rfl, hu⟩).1
  have hP0nn : 0 ≤ P0 := by
    rw [hP0eq]
    exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg _) hsu (by linarith)))
      (by linarith)
  -- normalizations
  set S := |s| ^ (q + regionAlpha q) with hS
  have hspos : 0 < |s| := abs_pos.mpr hs.ne
  have hSpos : 0 < S := Real.rpow_pos_of_pos hspos _
  have hcoef : L / 4 * S = (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q := curveU_coefficient hL hq hv
  have hGs' : G s = L / 4 * S * Es := by rw [hGs, hcoef]
  set y := P0 / S with hy
  set w := |s| ^ (q + 2) / ((q + 2) * S) with hw
  set R := G u / G s with hR
  have hRform : R = 1 + I1 / (S * Es) := by
    rw [hR, hGu, hGs']
    have : L / 4 * S * Es ≠ 0 := by positivity
    field_simp
  have hEspos : 0 < Es := Real.exp_pos _
  have hR1 : 1 + y ≤ R := by
    rw [hRform, hy]
    have : P0 / S ≤ I1 / (S * Es) := by
      rw [div_le_div_iff₀ hSpos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hlow hSpos.le]
    linarith
  have hR2 : R ≤ 1 + y * Eu := by
    rw [hRform, hy]
    have h3 : I1 ≤ Eu * P0 * Es := hupp.trans (le_mul_of_one_le_right (by positivity) hEs1)
    have : I1 / (S * Es) ≤ P0 / S * Eu := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hSpos]
      nlinarith [mul_le_mul_of_nonneg_left h3 hSpos.le]
    linarith
  have hEu1 : 1 ≤ Eu := Real.one_le_exp (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hβ.le)
  have hynn : 0 ≤ y := div_nonneg hP0nn hSpos.le
  have hwnn : 0 ≤ w := by positivity
  obtain ⟨hb1, hb2, hb3⟩ := relErr_bounds hynn hwnn hEu1 hR1 hR2
  -- the formula for (∂_v r)_a
  have hdvr : 2 * (1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * q - 1 / 2) * (L / (q + 2)) * |v| ^ (-q) *
      |u| ^ (q + 2)) = 1 + y + w := by
    have hva : 0 < |v| := abs_pos.mpr hv.ne
    have h4 : (4 : ℝ) ^ (2 * q - 1 / 2) * (4 : ℝ) ^ (-2 * q - 1 / 2) = 1 / 4 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        show 2 * q - 1 / 2 + (-2 * q - 1 / 2) = -1 by ring]
      norm_num
    have hkey : (4 : ℝ) ^ (-2 * q - 1 / 2) * L * |v| ^ (-q) = 1 / S := by
      rw [Real.rpow_neg hva.le]
      have hvq : 0 < |v| ^ q := Real.rpow_pos_of_pos hva _
      have ha4 : 0 < (4 : ℝ) ^ (2 * q - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
      have hb : (4 : ℝ) ^ (-2 * q - 1 / 2) * L * S = |v| ^ q := by
        apply mul_left_cancel₀ ha4.ne'
        linear_combination (L * S) * h4 + hcoef
      have hb0 : (4 : ℝ) ^ (-2 * q - 1 / 2) * L ≠ 0 := by positivity
      rw [← hb]
      field_simp
    rw [hy, hw, hP0eq]
    have : (4 : ℝ) ^ (-2 * q - 1 / 2) * (L / (q + 2)) * |v| ^ (-q) =
        (4 : ℝ) ^ (-2 * q - 1 / 2) * L * |v| ^ (-q) / (q + 2) := by ring
    rw [show 2 * (1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * q - 1 / 2) * (L / (q + 2)) * |v| ^ (-q) *
      |u| ^ (q + 2)) = 1 + (4 : ℝ) ^ (-2 * q - 1 / 2) * L * |v| ^ (-q) * |u| ^ (q + 2) / (q + 2)
      by ring, hkey]
    have hq2 : (q + 2) ≠ 0 := by linarith
    field_simp
    ring
  have hwle : w ≤ |u| ^ β / (q + 2) := by
    have hw' : w = |s| ^ β / (q + 2) := by
      have hsplit : |s| ^ (q + 2) = |s| ^ β * S := by
        rw [hS, ← Real.rpow_add hspos]; congr 1; rw [hβdef]; ring
      rw [hw, hsplit]
      field_simp
    rw [hw']
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hsu hβ.le) (by linarith)
  refine ⟨(1 + y + w) / R - 1, ?_, ?_⟩
  · have hx : 0 ≤ |u| ^ β / β := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hβ.le
    have hlo := exp_sub_one_or_one hx hb2 hb3
    have hA : 0 ≤ 1 / (q + 2) * |u| ^ β := by
      have : 0 ≤ |u| ^ β := Real.rpow_nonneg (abs_nonneg _) _
      have : 0 ≤ 1 / (q + 2) := by
        have : 0 < q + 2 := by linarith
        positivity
      positivity
    have hB : 0 ≤ 3 / β * |u| ^ β := by
      have : 0 ≤ |u| ^ β := Real.rpow_nonneg (abs_nonneg _) _
      positivity
    have h3 : 3 * (|u| ^ β / β) = 3 / β * |u| ^ β := by ring
    have h4 : |u| ^ β / (q + 2) = 1 / (q + 2) * |u| ^ β := by ring
    rw [abs_le, add_mul]
    constructor
    · linarith
    · linarith
  · rw [hexp, hdvr, hR]
    have h1 : (0 : ℝ) < 1 + y + w := by linarith
    have h2 := hGpos u hu
    have h3 := hGpos s le_rfl
    field_simp
    ring

/-- Graph node `P:dv-phi-a-leading-asymptotic#exp-integral-factor` (arXiv v1 L.1516–1517, proof of
Lemma 4.1): for `Λ < 0`, `c² = (2n-1)/(2n)` and every `(u,v) ∈ ℛ^II`,
`exp ∫_{u_𝒞(v)}^u (|Λ|/4)|u'| γ_a(u',v) du' = (1/(2(∂_v r)_a))(1 + O(|u|^{2-α}))`.
The constant is fixed by `n` (and `|Λ|`) before `c`, `u_in` and the point are chosen. The three
source inputs (the identity `identity g_a = du log`, the formula for `(∂_v r)_a`, and
`|u_𝒞(v)|^{c²+2}|v|^{-c²} ≲ |u|^{2-α}`) are proved here from the definitions, not assumed. -/
theorem dvPhiALeadingAsymptotic_expIntegralFactor (n : ℕ) (hn : 1 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) → ∀ uIn : ℝ,
      ∀ p ∈ regionII c Λ uIn, ∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        Real.exp (∫ u' in uCurve c Λ p.2..p.1, |Λ| / 4 * |u'| * gammaA c Λ (u', p.2)) =
          1 / (2 * dvRA c Λ p) * (1 + e) := by
  set q : ℝ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) with hqdef
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hβ : 0 < 2 - regionAlpha q := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  refine ⟨1 / (q + 2) + 3 / (2 - regionAlpha q), by
    have : 0 < q + 2 := by linarith
    positivity, ?_⟩
  intro c hc uIn p hp
  obtain ⟨u, v⟩ := p
  have hc0 : 0 < c ^ 2 := hc ▸ hq
  have hv : v < 0 := hp.2.2.2
  have hu : u ≤ curveU |Λ| (c ^ 2) v := ((CompRem183.mem_regionII_iff hΛ hc0 hv).1 hp).2
  obtain ⟨e, he, hexp⟩ := expFactor_slice hΛ hc0 (hc ▸ hq1) hv hu
  refine ⟨e, ?_, ?_⟩
  · have : alphaC c = regionAlpha q := by rw [alphaC, regionAlpha, hc]
    simpa only [this, hc] using he
  · have hfun : (fun u' => |Λ| / 4 * |u'| * gammaA c Λ (u', v)) =
        fun u' => |Λ| / 4 * |u'| * Rii153.gammaA |Λ| (c ^ 2) (u', v) := by
      funext u'; rw [gammaA_eq_rii hΛ.ne hc0 hv]
    simp only [dvRA]
    rw [hfun, uCurve_eq_curveU hΛ.ne hc0 hv]
    exact hexp

end CriticalCollapse.Mixed204
