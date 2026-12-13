module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Section6.RegionIIEpsS1Set
public import CriticalCollapse.Section6.CoordVEpsMap
public import CriticalCollapse.Section6.TildeVMap
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.B0.Regions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace CriticalCollapse

namespace Cond

open Set

private theorem abs_uEpsVal_mem_Ioo {ε : ℝ} (hε : 0 < ε) :
    |uEpsVal ε| ∈ Ioo (0 : ℝ) 1 := by
  unfold uEpsVal
  rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (one_div_pos.mpr hε))⟩

private theorem exteriorCurve_at_neg_two {c t : ℝ} (hc : c ≠ 0) :
    vCurve c (-2) t = -((4 : ℝ) ^ (-2 : ℝ) * |t| ^ (c ^ 2 + 2)) := by
  have hpow : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    unfold alphaC
    field_simp
    ring
  have hbase : (4 : ℝ) ^ (-(1 / (2 * c ^ 2))) * (2 : ℝ) ^ (1 / c ^ 2) = 1 := by
    have he : (2 : ℝ) * (-(1 / (2 * c ^ 2))) = -(1 / c ^ 2) := by
      field_simp
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      he, ← Real.rpow_add (by norm_num)]
    simp
  unfold vCurve zC
  rw [hpow, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 4),
    show |(-2 : ℝ)| = 2 by norm_num]
  congr 1
  calc
    _ = (4 : ℝ) ^ (-2 : ℝ) *
        ((4 : ℝ) ^ (-(1 / (2 * c ^ 2))) * (2 : ℝ) ^ (1 / c ^ 2)) *
        |t| ^ (c ^ 2 + 2) := by ring
    _ = _ := by rw [hbase, mul_one]

/-- At Λ = -2 the two curve coefficients agree. The perturbation lowers the
power of |uε|, placing the perturbed seam strictly below the background seam. -/
theorem exteriorPerturbedSeam_lt_background {c ε : ℝ} (hc : 0 < c)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    vCurve ((1 - ε) * c) (-2) (uEpsVal ε) < vCurve c (-2) (uEpsVal ε) := by
  have hcε : 0 < (1 - ε) * c := mul_pos (sub_pos.mpr hε.2) hc
  have hcεc : (1 - ε) * c < c := by nlinarith [mul_pos hε.1 hc]
  have ht := abs_uEpsVal_mem_Ioo hε.1
  have hp : ((1 - ε) * c) ^ 2 + 2 < c ^ 2 + 2 := by
    nlinarith [mul_pos (sub_pos.mpr hcεc) (add_pos hc hcε)]
  rw [exteriorCurve_at_neg_two hcε.ne', exteriorCurve_at_neg_two hc.ne']
  exact neg_lt_neg (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_gt ht.1 ht.2 hp)
    (Real.rpow_pos_of_pos (by norm_num) _))

/-- The endpoint used in the frozen terminal trace is outside the domain of
the frozen background's supplied (u,V) fields. -/
theorem exteriorPerturbedSeam_not_mem_background {n : ℕ} (hn : 0 < n)
    {c uIn V₀ ε : ℝ} (hc : 0 < c) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    (uEpsVal ε, coordV n (vCurve ((1 - ε) * c) (-2) (uEpsVal ε))) ∉
      regionIIV n c (-2) uIn ∪
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀} := by
  let t := uEpsVal ε
  let v := vCurve ((1 - ε) * c) (-2) t
  have ht : t < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hcε : 0 < (1 - ε) * c := mul_pos (sub_pos.mpr hε.2) hc
  have hv : v < 0 := by
    dsimp only [v]
    rw [exteriorCurve_at_neg_two hcε.ne']
    exact neg_lt_zero.mpr (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
  have hx : 0 < (1 / (2 * (n : ℝ))) := by positivity
  have hV : coordV n v < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  rintro (⟨p, hp, hEq⟩ | hp)
  · have hu : p.1 = t := congrArg Prod.fst hEq
    have hcoord : coordV n p.2 = coordV n v := congrArg Prod.snd hEq
    have hcurve : vCurve c (-2) t ≤ p.2 := by
      rw [← hu]
      exact hp.2.2.1
    have hvp : v < p.2 := (exteriorPerturbedSeam_lt_background hc hε).trans_le hcurve
    have habs : |p.2| < |v| := by
      rw [abs_of_neg hp.2.2.2, abs_of_neg hv]
      exact neg_lt_neg hvp
    have hlt : coordV n v < coordV n p.2 :=
      neg_lt_neg (Real.rpow_lt_rpow (abs_nonneg _) habs hx)
    exact hlt.ne hcoord.symm
  · exact hV.not_ge hp.2.2.1

/-- The same endpoint belongs to the wider chart domain required by the
predecessor interfaces. -/
theorem exteriorPerturbedSeam_mem_b0P_diff_background {n : ℕ} (hn : 0 < n)
    {c uIn V₀ ε : ℝ} (hc : 0 < c) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (huIn : uIn ≤ uEpsVal ε) (hV₀ : 0 ≤ V₀) :
    (uEpsVal ε, coordV n (vCurve ((1 - ε) * c) (-2) (uEpsVal ε))) ∈
      B0.b0P n uIn V₀ \ (regionIIV n c (-2) uIn ∪
        {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}) := by
  refine ⟨?_, exteriorPerturbedSeam_not_mem_background hn hc hε⟩
  let t := uEpsVal ε
  let cε := (1 - ε) * c
  let v := vCurve cε (-2) t
  have ht : t < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hcε : 0 < cε := mul_pos (sub_pos.mpr hε.2) hc
  have htAbs : |t| ∈ Ioo (0 : ℝ) 1 := abs_uEpsVal_mem_Ioo hε.1
  have hCurve : v = -((4 : ℝ) ^ (-2 : ℝ) * |t| ^ (cε ^ 2 + 2)) :=
    exteriorCurve_at_neg_two hcε.ne'
  have hv : v < 0 := by
    rw [hCurve]
    exact neg_lt_zero.mpr (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos htAbs.1 _))
  have hpow : |t| ^ (cε ^ 2 + 2) ≤ |t| := calc
    _ ≤ |t| ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge htAbs.1 htAbs.2.le (by nlinarith [sq_nonneg cε])
    _ = _ := Real.rpow_one _
  have hcoef : (4 : ℝ) ^ (-2 : ℝ) ≤ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
  have htv : t ≤ v := calc
    t = -|t| := by rw [abs_of_neg ht, neg_neg]
    _ ≤ v := by
      rw [hCurve, neg_le_neg_iff]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hcoef).trans hpow
  exact ⟨huIn, ht, (B0.b0Vchart_le_iff hn ht hv).mpr htv,
    (B0.b0Vchart_neg hv).le.trans hV₀⟩

private theorem intervalIntegral_eq_below {f : ℝ → ℝ} {V W b : ℝ}
    (hV : V < b) (hW : W < b) (hZero : ∀ x < b, f x = 0) :
    (∫ x in 0..W, f x) = ∫ x in 0..V, f x := by
  have he : EqOn f (fun _ => 0) (uIcc V W) := fun x hx =>
    hZero x (lt_of_le_of_lt hx.2 (max_lt hV hW))
  have hInt : IntervalIntegrable f MeasureTheory.volume V W :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr (he.mono uIoc_subset_uIcc).symm
  by_cases h : IntervalIntegrable f MeasureTheory.volume 0 V
  · rw [← intervalIntegral.integral_add_adjacent_intervals h hInt,
      intervalIntegral.integral_congr he]
    simp
  · have h' : ¬IntervalIntegrable f MeasureTheory.volume 0 W := fun hw => h (hw.trans hInt.symm)
    rw [intervalIntegral.integral_undef h', intervalIntegral.integral_undef h]

private theorem tildeVMap_eq_below {P : Set (ℝ × ℝ)} {c t ε V W b : ℝ}
    (ΩV rV : ℝ × ℝ → ℝ) (hε : ε * (2 - ε) ≠ 0) (hV : V < b) (hW : W < b)
    (hOut : ∀ W < b, (t, W) ∉ closure P) :
    tildeVMap P c t ε ΩV rV W = tildeVMap P c t ε ΩV rV V := by
  unfold tildeVMap
  refine intervalIntegral_eq_below hV hW ?_
  intro x hx
  have hPartial : partialV P rV (t, x) = 0 := by
    simp only [partialV, fderivWithin_zero_of_notMem_closure (hOut x hx),
      zero_apply]
  simp only [hPartial, div_zero, Real.zero_rpow hε]

private theorem exteriorBackground_closure_above_curve {n : ℕ} (hn : 0 < n)
    {c : ℝ} (hc : 0 < c) (uIn V₀ : ℝ) :
    closure (regionIIV n c (-2) uIn ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}) ⊆
      {p : ℝ × ℝ | coordV n (vCurve c (-2) p.1) ≤ p.2} := by
  let B := fun u => coordV n (vCurve c (-2) u)
  have hExp : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hv : Continuous (vCurve c (-2)) := by
    rw [show vCurve c (-2) = fun u => -((4 : ℝ) ^ (-2 : ℝ) * |u| ^ (c ^ 2 + 2)) from
      funext fun _ => exteriorCurve_at_neg_two hc.ne']
    exact (continuous_const.mul (continuous_id.abs.rpow_const
      (fun _ => Or.inr (by positivity)))).neg
  have hB : Continuous B := (hv.abs.rpow_const (fun _ => Or.inr hExp)).neg
  apply closure_minimal _ (isClosed_le (hB.comp continuous_fst) continuous_snd)
  rintro p (⟨q, hq, rfl⟩ | hp)
  · have hvq : vCurve c (-2) q.1 ≤ q.2 := hq.2.2.1
    exact (B0.b0Vchart_le_iff hn (hvq.trans_lt hq.2.2.2) hq.2.2.2).mpr hvq
  · have hB0 : B p.1 ≤ 0 := neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)
    exact hB0.trans hp.2.2.1

private theorem exteriorPerturbedSeam_coord_lt {n : ℕ} (hn : 0 < n)
    {c ε : ℝ} (hc : 0 < c) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    coordV n (vCurve ((1 - ε) * c) (-2) (uEpsVal ε)) <
      coordV n (vCurve c (-2) (uEpsVal ε)) := by
  have hv := exteriorPerturbedSeam_lt_background hc hε
  have hb : vCurve c (-2) (uEpsVal ε) < 0 := by
    rw [exteriorCurve_at_neg_two hc.ne']
    exact neg_lt_zero.mpr (mul_pos (by positivity)
      (Real.rpow_pos_of_pos (abs_uEpsVal_mem_Ioo hε.1).1 _))
  exact (B0.b0Vchart_lt_iff hn (hv.trans hb) hb).mpr hv

/-- The frozen chart identifies the perturbed endpoint with every label between
that endpoint and the background seam, excluding the background seam itself. -/
theorem exteriorFrozenChart_eq_below_background {n : ℕ} (hn : 0 < n)
    {c uIn V₀ ε W : ℝ} (hc : 0 < c) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ΩV rV : ℝ × ℝ → ℝ) :
    let t := uEpsVal ε
    let P := regionIIV n c (-2) uIn ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
    let V := coordV n (vCurve ((1 - ε) * c) (-2) t)
    W < coordV n (vCurve c (-2) t) →
      tildeVMap P c t ε ΩV rV W = tildeVMap P c t ε ΩV rV V := by
  intro t P V hW
  have hV : V < coordV n (vCurve c (-2) t) :=
    exteriorPerturbedSeam_coord_lt hn hc hε
  have hPower : ε * (2 - ε) ≠ 0 :=
    (mul_pos hε.1 (sub_pos.mpr (hε.2.trans one_lt_two))).ne'
  have hClosure : closure P ⊆ {p : ℝ × ℝ | coordV n (vCurve c (-2) p.1) ≤ p.2} :=
    exteriorBackground_closure_above_curve hn hc uIn V₀
  refine @tildeVMap_eq_below P c t ε V W _ ΩV rV hPower hV hW ?_
  intro x hx hmem
  have hBound : coordV n (vCurve c (-2) t) ≤ x := @hClosure (t, x) hmem
  exact hx.not_ge hBound

/-- The frozen outgoing coordinate has zero derivative at the perturbed seam.
The whole interval below the background seam lies outside the closure of the
domain used to differentiate the radius. -/
theorem exteriorFrozenChart_deriv_seam {n : ℕ} (hn : 0 < n)
    {c uIn V₀ ε : ℝ} (hc : 0 < c) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (ΩV rV : ℝ × ℝ → ℝ) :
    let t := uEpsVal ε
    let P := regionIIV n c (-2) uIn ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
    let V := coordV n (vCurve ((1 - ε) * c) (-2) t)
    deriv (tildeVMap P c t ε ΩV rV) V = 0 := by
  let t := uEpsVal ε
  let P := regionIIV n c (-2) uIn ∪
    {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
  let V := coordV n (vCurve ((1 - ε) * c) (-2) t)
  let B := fun u => coordV n (vCurve c (-2) u)
  change deriv (tildeVMap P c t ε ΩV rV) V = 0
  have hV : V < B t := exteriorPerturbedSeam_coord_lt hn hc hε
  have hLoc : tildeVMap P c t ε ΩV rV =ᶠ[nhds V] fun _ => tildeVMap P c t ε ΩV rV V := by
    filter_upwards [Iio_mem_nhds hV] with W hW
    exact exteriorFrozenChart_eq_below_background (uIn := uIn) (V₀ := V₀) hn hc hε ΩV rV hW
  exact (hLoc.hasDerivAt_iff.mpr (hasDerivAt_const V _)).deriv

/-- The frozen chart cannot supply an inverse on the predecessor terminal interval. -/
theorem exteriorFrozenChart_not_injOn {n : ℕ} (hn : 0 < n)
    {c uIn V₀ ε : ℝ} (hc : 0 < c) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hV₀ : 0 ≤ V₀) (ΩV rV : ℝ × ℝ → ℝ) :
    let t := uEpsVal ε
    let P := regionIIV n c (-2) uIn ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
    let V := coordV n (vCurve ((1 - ε) * c) (-2) t)
    ¬ InjOn (tildeVMap P c t ε ΩV rV) (Icc V V₀) := by
  intro t P V hInj
  let B := coordV n (vCurve c (-2) t)
  let W := (V + B) / 2
  have hV : V < B := exteriorPerturbedSeam_coord_lt hn hc hε
  have hVW : V < W := by
    dsimp only [W]
    linarith
  have hWB : W < B := by
    dsimp only [W]
    linarith
  have hB₀ : B ≤ V₀ := (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)).trans hV₀
  have hEq := exteriorFrozenChart_eq_below_background (uIn := uIn) (V₀ := V₀)
    hn hc hε ΩV rV hWB
  exact hVW.ne (hInj ⟨le_rfl, hV.le.trans hB₀⟩ ⟨hVW.le, hWB.le.trans hB₀⟩ hEq.symm)

/-- At the top corner, the frozen lapse matching equation has zero left-hand
side and strictly positive right-hand side for every choice of the chart fields. -/
theorem exteriorFrozenSeam_lapse_ne {n : ℕ} (hn : 0 < n)
    {c uIn V₀ ε : ℝ} (hc : 0 < c) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (huIn : uIn ≤ uEpsVal ε) (ΩV rV Ωε rε φε ΩT : ℝ × ℝ → ℝ)
    (hSol : IsDoubleNullSolution 3 (-2)
      (regionIEpsSet c (-2) uIn ε ∪ regionIIEpsS1Set c (-2) uIn ε) Ωε rε φε) :
    let t := uEpsVal ε
    let v := vCurve ((1 - ε) * c) (-2) t
    let V := coordV n v
    let P := regionIIV n c (-2) uIn ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
    let T := tildeVMap P c t ε ΩV rV
    ΩT (t, T V) * deriv T V ≠ 2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1) * Ωε (t, v) := by
  dsimp only
  rw [exteriorFrozenChart_deriv_seam (uIn := uIn) (V₀ := V₀) hn hc hε, mul_zero]
  let t := uEpsVal ε
  let v := vCurve ((1 - ε) * c) (-2) t
  let V := coordV n v
  have hCorner : (t, v) ∈ regionIIEpsS1Set c (-2) uIn ε :=
    ⟨huIn, le_rfl, le_rfl, le_rfl⟩
  have hΩ : 0 < Ωε (t, v) := hSol.2.2.2.2.2.1 _ (Or.inr hCorner)
  have hcε : 0 < (1 - ε) * c := mul_pos (sub_pos.mpr hε.2) hc
  have hv : v < 0 := by
    dsimp only [v]
    rw [exteriorCurve_at_neg_two hcε.ne']
    exact neg_lt_zero.mpr (mul_pos (by positivity)
      (Real.rpow_pos_of_pos (abs_uEpsVal_mem_Ioo hε.1).1 _))
  have hV : V < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hCoeff : 0 < 2 * (n : ℝ) := by positivity
  exact (mul_pos (mul_pos hCoeff (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)) hΩ).ne

end Cond
end CriticalCollapse
