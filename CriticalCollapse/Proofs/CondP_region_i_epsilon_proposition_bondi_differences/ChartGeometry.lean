module

public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.Cond

open Set

/-- Graph nodes RIE-BC3/RIE-B01 (RIEPS-CLOSE §5.2): the actual epsilon
region is compact and has interval vertical slices. Neither fact requires
a chart extension beyond the retained boundary. -/
theorem epsilonRegion_compact_slices (uIn uE c Lambda eps : ℝ) :
    IsCompact (NCData.regionIEps uIn uE c Lambda eps) ∧
    ∀ u : ℝ, ({v : ℝ | (u,v) ∈ NCData.regionIEps uIn uE c Lambda eps}).OrdConnected := by
  have hq : 0 ≤ 1 + NCData.alphaEps c eps / (NCData.cEps c eps)^(2 : ℕ) := by
    unfold NCData.alphaEps
    positivity
  have hc : Continuous (NCData.vCurveEps c Lambda eps) := by
    unfold NCData.vCurveEps
    exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hq))
  have hclosed : IsClosed (NCData.regionIEps uIn uE c Lambda eps) := by
    convert (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd (hc.comp continuous_fst)))) using 1
    ext p
    simp only [NCData.regionIEps, mem_ofPred_eq, mem_inter_iff, Function.comp_apply]
    tauto
  have hneg (u : ℝ) : NCData.vCurveEps c Lambda eps u ≤ 0 := by
    unfold NCData.vCurveEps
    have h4 : 0 ≤ (4 : ℝ)^(NCData.zEps c eps) := Real.rpow_nonneg (by norm_num) _
    have hL : 0 ≤ |Lambda|^((1 / (NCData.cEps c eps)^(2 : ℕ)) : ℝ) :=
      Real.rpow_nonneg (abs_nonneg _) _
    have hu : 0 ≤ |u|^((1 + NCData.alphaEps c eps / (NCData.cEps c eps)^(2 : ℕ)) : ℝ) :=
      Real.rpow_nonneg (abs_nonneg _) _
    change -((4 : ℝ)^(NCData.zEps c eps)) *
      |Lambda|^((1 / (NCData.cEps c eps)^(2 : ℕ)) : ℝ) *
      |u|^((1 + NCData.alphaEps c eps / (NCData.cEps c eps)^(2 : ℕ)) : ℝ) ≤ 0
    simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg (mul_nonneg h4 hL) hu)
  refine ⟨(isCompact_Icc (a := (uIn,uIn)) (b := (uE,0))).of_isClosed_subset hclosed ?_, ?_⟩
  · intro p hp
    exact ⟨⟨hp.1, hp.1.trans hp.2.2.1⟩, ⟨hp.2.1, hp.2.2.2.trans (hneg p.1)⟩⟩
  · intro u
    by_cases h : uIn ≤ u ∧ u ≤ uE
    · have he : {v : ℝ | (u,v) ∈ NCData.regionIEps uIn uE c Lambda eps} =
          Icc u (NCData.vCurveEps c Lambda eps u) := by
        ext v
        simp [NCData.regionIEps, h.1, h.2]
      rw [he]
      exact ordConnected_Icc
    · have he : {v : ℝ | (u,v) ∈ NCData.regionIEps uIn uE c Lambda eps} = ∅ := by
        ext v
        simp only [NCData.regionIEps, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        tauto
      rw [he]
      exact ordConnected_empty

/-- The background region has interval vertical sections. -/
theorem backgroundRegion_vertical {d K uIn : ℝ} (u : ℝ) :
    ({v : ℝ | (u, v) ∈ Ri211.regionK d K uIn}).OrdConnected := by
  by_cases h : uIn ≤ u ∧ u < 0
  · have he : {v : ℝ | (u, v) ∈ Ri211.regionK d K uIn} =
        Icc u (-(K * |u| ^ (d + 2))) := by
      ext v
      simp [Ri211.regionK, h.1, h.2]
    rw [he]
    exact ordConnected_Icc
  · have he : {v : ℝ | (u, v) ∈ Ri211.regionK d K uIn} = ∅ := by
      ext v
      simp only [Ri211.regionK, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      tauto
    rw [he]
    exact ordConnected_empty

/-- For a sufficiently late initial cone, the epsilon chart uses points in
the original background strip with its unshifted curve coefficient. -/
theorem epsilonRegion_subset_original {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) (1/16),
      NCData.regionIEps uIn (Elem.uEps ε) (Elem.b0c n) Λ ε ⊆
        Ri211.regionK ((Elem.b0c n)^2) (NCData.curveCoeffEps (Elem.b0c n) Λ 0) uIn := by
  let c := Elem.b0c n
  let L := Real.log |Λ| - Real.log 4 / 2
  let U := min (1/2 : ℝ) (Real.exp (-4 * |L|))
  refine ⟨U, lt_min (by norm_num) (Real.exp_pos _), min_le_left _ _, ?_⟩
  intro uIn hIn ε hε p hp
  let d := c^2
  let b := (NCData.cEps c ε)^2
  have hd : (7/8 : ℝ) ≤ d ∧ d < 1 := (Elem.b0Par_c_sq_mem n hn).1
  have hbeq : b = (1-ε)^2 * d := by simp [b, d, NCData.cEps, mul_pow]
  have hb : (1/2 : ℝ) ≤ b := by
    rw [hbeq]
    calc
      (1/2 : ℝ) ≤ (15/16)^2 * (7/8) := by norm_num
      _ ≤ (1-ε)^2 * d := by gcongr <;> linarith [hε.2]
  have hbd : b ≤ d := by
    rw [hbeq]
    exact mul_le_of_le_one_left (by linarith [hd.1])
      (by nlinarith [hε.1, hε.2])
  have hd0 : 0 < d := by linarith [hd.1]
  have hb0 : 0 < b := by linarith
  have hbprod : (1/4 : ℝ) ≤ b*d := by
    calc
      (1/4 : ℝ) = (1/2)*(1/2) := by norm_num
      _ ≤ b*d := mul_le_mul hb (by linarith [hd.1]) (by norm_num) (by linarith)
  have hK (δ : ℝ) : 0 < NCData.curveCoeffEps c Λ δ := by
    unfold NCData.curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hu : p.1 < 0 := hp.2.1.trans_lt (Elem.uEps_neg hε.1)
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hsmall : |p.1| ≤ Real.exp (-4 * |L|) := by
    rw [abs_of_neg hu]
    exact (neg_le.mp (hIn.1.trans hp.1)).trans (min_le_right _ _)
  have hlog := (Real.log_le_log_iff hU (Real.exp_pos _)).mpr hsmall
  rw [Real.log_exp] at hlog
  have hcoef (δ : ℝ) : Real.log (NCData.curveCoeffEps c Λ δ) =
      -2 * Real.log 4 + L / (NCData.cEps c δ)^2 := by
    unfold NCData.curveCoeffEps NCData.zEps L
    simp only [Real.rpow_eq_pow]
    rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _).ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 4), Real.log_rpow (abs_pos.mpr hΛ.ne)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hsign : -(d-b)*Real.log |p.1| + (d-b)*(L/(b*d)) ≥ 0 := by
    have hinv : 1/(b*d) ≤ 4 := (div_le_iff₀ (mul_pos hb0 hd0)).mpr (by linarith)
    have hLbound : -4 * |L| ≤ L/(b*d) := by
      calc
        -4 * |L| ≤ (-|L|) * (1/(b*d)) := by
          have hh := mul_le_mul_of_nonneg_left hinv (abs_nonneg L)
          linarith
        _ ≤ L/(b*d) := by
          rw [← div_eq_mul_one_div]
          exact div_le_div_of_nonneg_right (neg_abs_le L) (mul_nonneg hb0.le hd0.le)
    have hh := mul_le_mul_of_nonneg_left (hlog.trans hLbound) (sub_nonneg.mpr hbd)
    linarith
  have hcurves : NCData.curveCoeffEps c Λ 0 * |p.1|^(d+2) ≤
      NCData.curveCoeffEps c Λ ε * |p.1|^(b+2) := by
    apply (Real.log_le_log_iff (mul_pos (hK 0) (Real.rpow_pos_of_pos hU _))
      (mul_pos (hK ε) (Real.rpow_pos_of_pos hU _))).mp
    rw [Real.log_mul (hK 0).ne' (Real.rpow_pos_of_pos hU _).ne',
      Real.log_mul (hK ε).ne' (Real.rpow_pos_of_pos hU _).ne', hcoef, hcoef,
      Real.log_rpow hU, Real.log_rpow hU]
    simp only [NCData.cEps, sub_zero, one_mul] at ⊢
    change -2 * Real.log 4 + L/d + (d+2)*Real.log |p.1| ≤
      -2 * Real.log 4 + L/b + (b+2)*Real.log |p.1|
    have hLpart : L/b - L/d = (d-b)*(L/(b*d)) := by
      field_simp [hd0.ne', hb0.ne']
    nlinarith only [hsign, hLpart]
  have hcurve : NCData.vCurveEps c Λ ε p.1 =
      -(NCData.curveCoeffEps c Λ ε * |p.1|^(b+2)) := by
    have hα : NCData.alphaEps c ε / b = b + 1 := by
      change b*(b+1)/b = b+1
      field_simp [hb0.ne']
    unfold NCData.vCurveEps NCData.curveCoeffEps
    change -_ * _ * |p.1|^(1 + NCData.alphaEps c ε / b) = _
    rw [hα, show 1 + (b + 1) = b + 2 by ring]
    ring
  exact ⟨hp.1, hu, hp.2.2.1, hp.2.2.2.trans (hcurve.symm ▸ neg_le_neg hcurves)⟩

end CriticalCollapse.Cond
