module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainA.CurveComparison

@[expose] public section

namespace CriticalCollapse.Cond

open Set

theorem frozenCutoff_eq (ε : ℝ) : uEpsVal ε = Elem.uEps ε := rfl

theorem frozenRegionIEps_eq (c Λ uIn ε : ℝ) :
    regionIEpsSet c Λ uIn ε = NCData.regionIEps uIn (Elem.uEps ε) c Λ ε := by
  have hcurve (u : ℝ) : vCurve ((1 - ε) * c) Λ u = NCData.vCurveEps c Λ ε u := by
    unfold vCurve NCData.vCurveEps NCData.zEps NCData.alphaEps NCData.cEps alphaC zC
    rw [neg_mul, neg_mul]
    rfl
  ext p
  simp only [regionIEpsSet, NCData.regionIEps, Set.mem_ofPred_eq, frozenCutoff_eq, hcurve]

theorem frozenRegionI_eq_regionK {c : ℝ} (hc : c ≠ 0) (Λ uIn : ℝ) :
    regionI c Λ uIn = Ri211.regionK (c^2) (NCData.curveCoeffEps c Λ 0) uIn := by
  have hc₂ : c^2 ≠ 0 := pow_ne_zero 2 hc
  have hexp : 1 + alphaC c / c^2 = c^2 + 2 := by
    unfold alphaC
    field_simp
    ring
  have hK : NCData.curveCoeffEps c Λ 0 = (4 : ℝ)^zC c * |Λ|^(1 / c^2) := by
    simp [NCData.curveCoeffEps, NCData.zEps, NCData.cEps, zC]
  ext p
  simp only [regionI, Ri211.regionK, Set.mem_ofPred_eq, hexp, hK]

theorem frozenRegionIEps_subset_background {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) :
    regionIEpsSet c Λ uIn ε ⊆ regionI c Λ uIn ∪ regionII c Λ uIn := by
  intro q hq
  have hu : q.1 < 0 := hq.2.1.trans_lt (Elem.uEps_neg hε)
  rcases le_total q.2 (vCurve c Λ q.1) with hcurve | hcurve
  · exact Or.inl ⟨hq.1, hu, hq.2.2.1, hcurve⟩
  · have hΛabs := abs_pos.mpr hΛ.ne
    have huAbs := abs_pos.mpr hu.ne
    have hv : vCurve ((1 - ε) * c) Λ q.1 < 0 := by
      unfold vCurve
      exact neg_neg_of_pos (by positivity)
    exact Or.inr ⟨hq.1, hu, hcurve, hq.2.2.2.trans_lt hv⟩

/-- At an incoming time the frozen background domain extends past the
background strip in the predecessor interfaces. -/
theorem exists_mem_frozenBackground_outside_regionI
    {c Λ uIn : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) :
    ∃ p : ℝ × ℝ, p ∈ regionI c Λ uIn ∪ regionII c Λ uIn ∧ p ∉ regionI c Λ uIn := by
  let v := vCurve c Λ uIn
  have hv : v < 0 := by
    have hΛ' := abs_pos.mpr hΛ.ne
    have hu' := abs_pos.mpr huIn.ne
    dsimp [v, vCurve]
    exact neg_neg_of_pos (by positivity)
  refine ⟨(uIn, v / 2), Or.inr ⟨le_rfl, huIn, ?_, ?_⟩, ?_⟩
  · change v ≤ v / 2
    linarith
  · change v / 2 < 0
    linarith
  · intro hp
    have h := hp.2.2.2
    change v / 2 ≤ v at h
    linarith

/-- The incoming term in the frozen weighted energy can be clipped at the
cone. Its within-domain derivative vanishes strictly past the cone. -/
theorem frozenIncomingEnergy_eq_clipped {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u v a : ℝ} (huv : u ≤ v) (hua : u ≤ a)
    (hD : D ⊆ {p | p.1 ≤ a}) :
    (∫ t in u..v, partialU D f (t, v)^2) =
      ∫ t in u..min v a, partialU D f (t, v)^2 := by
  by_cases hva : v ≤ a
  · rw [min_eq_left hva]
  · have hav := le_of_lt (lt_of_not_ge hva)
    rw [min_eq_right hav]
    let g : ℝ → ℝ := fun t => partialU D f (t, v)^2
    change (∫ t in u..v, g t) = ∫ t in u..a, g t
    rw [← intervalIntegral.integral_indicator (f := g) (show a ∈ Icc u v from ⟨hua, hav⟩)]
    apply intervalIntegral.integral_congr_Ioo_of_le huv
    intro t _
    change g t = (Iic a).indicator g t
    by_cases hta : t ≤ a
    · exact (Set.indicator_of_mem (show t ∈ Iic a from hta) g).symm
    · have htD : (t, v) ∉ closure D := fun h =>
        hta (closure_minimal hD (isClosed_le continuous_fst continuous_const) h)
      have hz : g t = 0 := by
        simp [g, partialU, fderivWithin_zero_of_notMem_closure htD]
      rw [hz, Set.indicator_of_notMem (show t ∉ Iic a from hta) g]

/-- At sufficiently small incoming times, the moving curve bounds the
epsilon strip inside the original Region I with its unshifted coefficient. -/
theorem frozenRegionIEps_subset_regionI {c Λ : ℝ} (hΛ : Λ < 0)
    (hc : (7/8 : ℝ) ≤ c^2) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo (0 : ℝ) (1/16),
      regionIEpsSet c Λ uIn ε ⊆ regionI c Λ uIn := by
  let A := Real.log |Λ| - Real.log 4 / 2
  let U := Real.exp (-4 * |A|)
  refine ⟨U, Real.exp_pos _, ?_⟩
  intro uIn hu ε hε
  have hc0 : 0 < c^2 := by linarith
  have hcn : c ≠ 0 := sq_pos_iff.mp hc0
  rw [frozenRegionIEps_eq, frozenRegionI_eq_regionK hcn]
  intro p hp
  let d := c^2
  let b := (NCData.cEps c ε)^2
  have hbeq : b = (1-ε)^2*d := by simp only [b, d, NCData.cEps, mul_pow]
  have hb : (1/2 : ℝ) ≤ b := by
    rw [hbeq]
    calc
      (1/2 : ℝ) ≤ (15/16)^2 * (7/8) := by norm_num
      _ ≤ (1-ε)^2 * d := by gcongr <;> linarith [hε.2]
  have hb0 : 0 < b := by linarith
  have hbd : b ≤ d := by
    rw [hbeq]
    exact mul_le_of_le_one_left hc0.le (by nlinarith [hε.1, hε.2])
  have hprod : (1/4 : ℝ) ≤ b*d := by
    calc
      (1/4 : ℝ) = (1/2)*(1/2) := by norm_num
      _ ≤ b*d := mul_le_mul hb (by linarith) (by norm_num) (by linarith)
  have hpos : p.1 < 0 := hp.2.1.trans_lt (Elem.uEps_neg hε.1)
  have ht := abs_pos.mpr hpos.ne
  have hlog : Real.log |p.1| ≤ -4 * |A| := by
    rw [← Real.log_exp (-4 * |A|)]
    exact Real.log_le_log ht (by rw [abs_of_neg hpos]; exact neg_le.mp (hu.1.trans hp.1))
  have hA : -4 * |A| ≤ A/(b*d) := by
    have hinv : 1/(b*d) ≤ 4 := (div_le_iff₀ (mul_pos hb0 hc0)).mpr (by linarith)
    calc
      -4 * |A| ≤ (-|A|) * (1/(b*d)) := by nlinarith only [mul_le_mul_of_nonneg_left hinv (abs_nonneg A)]
      _ ≤ A/(b*d) := by rw [← div_eq_mul_one_div]; gcongr; exact neg_abs_le _
  have hdiff := mul_le_mul_of_nonneg_left (hlog.trans hA) (sub_nonneg.mpr hbd)
  have hL (e : ℝ) :
      Real.log (NCData.curveCoeffEps c Λ e * |p.1|^((NCData.cEps c e)^2+2)) =
        -2 * Real.log 4 + A / (NCData.cEps c e)^2 + ((NCData.cEps c e)^2+2)*Real.log |p.1| := by
    rw [Real.log_mul (RrChainA.rrP_curveCoefficient_pos hΛ).ne' (Real.rpow_pos_of_pos ht _).ne',
      Real.log_rpow ht]
    unfold NCData.curveCoeffEps NCData.zEps A
    simp only [Real.rpow_eq_pow]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.log_rpow (abs_pos.mpr hΛ.ne)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hCurve :
      NCData.curveCoeffEps c Λ 0 * |p.1|^(d+2) ≤ NCData.curveCoeffEps c Λ ε * |p.1|^(b+2) := by
    apply (Real.log_le_log_iff
      (mul_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (Real.rpow_pos_of_pos ht _))
      (mul_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (Real.rpow_pos_of_pos ht _))).mp
    have hL0 := hL 0
    simp only [NCData.cEps, sub_zero, one_mul] at hL0
    rw [hL0, hL ε]
    change -2 * Real.log 4 + A/d + (d+2)*Real.log |p.1| ≤
      -2 * Real.log 4 + A/b + (b+2)*Real.log |p.1|
    have hdiffA : A/b - A/d = (d-b)*(A/(b*d)) := by
      field_simp [hb0.ne', show d ≠ 0 from hc0.ne']
    nlinarith only [hdiff, hdiffA]
  have hUpper := hp.2.2.2
  rw [RrChainA.rrP_curveFormula (sq_pos_iff.mp hb0)] at hUpper
  exact ⟨hp.1, hpos, hp.2.2.1, hUpper.trans (neg_le_neg hCurve)⟩

end CriticalCollapse.Cond
