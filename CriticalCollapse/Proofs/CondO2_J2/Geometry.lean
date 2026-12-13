module

public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0 Elem NCData Rrx294

set_option autoImplicit false

theorem o2J2_vCurve_continuous {d Λ : ℝ} (hd : 0 < d ^ 2) : Continuous (vCurve d Λ) := by
  rw [show vCurve d Λ = fun u => -(Riid288.curveK d Λ * |u| ^ (d ^ 2 + 2)) from
    funext (Riid288.vCurve_eq hd)]
  exact ((continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).const_mul _).neg

/-- The entire closed matching interval lies in the audited first strip. -/
theorem o2J2_curve_mem_firstStrip {c Λ ε uIn u : ℝ} (hΛ : Λ < 0) (hε : 0 < ε)
    (hd : 0 < (cEps c ε) ^ 2) (hu : u ∈ Icc uIn (uEps ε)) :
    (u, vCurve (cEps c ε) Λ u) ∈ RrChainC.firstStrip c Λ uIn ε := by
  have hneg := uEps_neg hε
  have hmono := (O2Chain.o2Mj_curveMonotone hd hΛ).monotoneOn
    (hu.2.trans_lt hneg).le hneg.le hu.2
  have hseam : vCurve (cEps c ε) Λ (uEps ε) < 0 := by
    rw [Riid288.vCurve_eq hd]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos _ hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr hneg.ne) _))
  have hEq := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε)
  exact ⟨⟨hu.1, hu.2, (hEq u).le, hmono.trans hseam.le⟩,
    hmono.trans (hEq (uEps ε)).symm.le⟩

/-- The initial outgoing segment between the two matching-curve heights lies
in both domains used for the bracket identity. -/
theorem o2J2_initial_outgoing_segment {c Λ ε uIn : ℝ} {De : Set (ℝ × ℝ)}
    (hΛ : Λ < 0) (hd : 0 < (cEps c ε) ^ 2) (hab : uIn < uEps ε) (hb : uEps ε < 0)
    (hBase : (uIn, vCurve (cEps c ε) Λ uIn) ∈ b0D uIn)
    (hTop : (uEps ε, vCurve (cEps c ε) Λ (uEps ε)) ∈ b0D uIn)
    (hSub : RrChainC.firstStrip c Λ uIn ε ⊆ De) :
    let vc := vCurve (cEps c ε) Λ
    vc uIn < vc (uEps ε) ∧
      MapsTo (fun v => (uIn, v)) (Icc (vc uIn) (vc (uEps ε))) (b0D uIn ∩ De) := by
  intro vc
  refine ⟨O2Chain.o2Mj_curveMonotone hd hΛ (hab.trans hb).le hb.le hab, ?_⟩
  intro v hv
  have hv₀ : v < 0 := hv.2.trans_lt hTop.2.2
  have hEq := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε)
  refine ⟨⟨le_rfl, hBase.2.1.trans hv.1, hv₀⟩, hSub ?_⟩
  exact ⟨⟨le_rfl, hab.le, (hEq uIn).trans_le hv.1, hv₀.le⟩,
    hv.2.trans_eq (hEq (uEps ε)).symm⟩

/-- At the initial cone, the background regularity is within its domain. -/
theorem o2J2_initial_not_background_interior (uIn v : ℝ) :
    (uIn, v) ∉ interior (b0D uIn) := by
  intro hp
  have hSub : b0D uIn ⊆ Ici uIn ×ˢ (univ : Set ℝ) := fun _ h => ⟨h.1, mem_univ _⟩
  have h := interior_mono hSub hp
  rw [interior_prod_eq, interior_Ici, interior_univ] at h
  exact (lt_irrefl uIn) h.1

/-- Above the diagonal and below `v = 0`, local containment in the background
at the initial cone depends only on whether nearby perturbed points have
`u ≥ uIn`. -/
theorem o2J2_initial_background_mem_nhdsWithin_iff {uIn v : ℝ}
    {De : Set (ℝ × ℝ)} (huv : uIn < v) (hv : v < 0) :
    b0D uIn ∈ 𝓝[De] (uIn, v) ↔ ∀ᶠ q in 𝓝[De] (uIn, v), uIn ≤ q.1 := by
  constructor
  · intro h
    change ∀ᶠ q in 𝓝[De] (uIn, v), q ∈ b0D uIn at h
    exact h.mono fun _ hq => hq.1
  · intro h
    have hDiag : {q : ℝ × ℝ | q.1 < q.2} ∈ 𝓝 (uIn, v) :=
      (isOpen_lt continuous_fst continuous_snd).mem_nhds huv
    have hNeg : {q : ℝ × ℝ | q.2 < 0} ∈ 𝓝 (uIn, v) :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds hv
    filter_upwards [h, nhdsWithin_le_nhds hDiag, nhdsWithin_le_nhds hNeg] with q hq hqDiag hqNeg
    exact ⟨hq, (show q.1 < q.2 from hqDiag).le, hqNeg⟩

/-- At the initial matching point, failure of local containment means that
perturbed points outside the closure of the background approach the point. -/
theorem o2J2_initial_frequently_outside {uIn v : ℝ} {De : Set (ℝ × ℝ)}
    (huv : uIn < v) (hv : v < 0) (hLocal : b0D uIn ∉ 𝓝[De] (uIn, v)) :
    ∃ᶠ q in 𝓝[De] (uIn, v), q ∉ closure (b0D uIn) := by
  have hLeft := not_eventually.mp (mt (o2J2_initial_background_mem_nhdsWithin_iff huv hv).mpr hLocal)
  have hClosure : closure (b0D uIn) ⊆ {q : ℝ × ℝ | uIn ≤ q.1} :=
    closure_minimal (fun _ hq => hq.1) (isClosed_le continuous_const continuous_fst)
  exact hLeft.mono fun _ hq hqClosure => hq (hClosure hqClosure)

/-- The frozen lower lapse bound makes its logarithm positive on a uniform
smaller cone. The exponent `c²(d² + 1)` is at least one half for `n ≥ 4`. -/
theorem o2J2_initial_log_lapse_cutoff {Cbg : ℝ} (hCbg : 0 < Cbg) :
    ∃ U > 0, ∀ {u k γ : ℝ}, u ∈ Ico (-U) 0 → 1 / 2 ≤ k →
      Cbg⁻¹ * |u| ^ (-k) ≤ γ → 0 < Real.log γ := by
  let t := (Cbg + 1)⁻¹
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hCt : Cbg * t < 1 := by
    dsimp only [t]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  refine ⟨t ^ 2, sq_pos_of_pos ht, ?_⟩
  intro u k γ hu hk hγ
  have hu₀ : 0 < |u| := abs_pos.mpr hu.2.ne
  have hU : |u| ≤ t ^ 2 := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have htSq : t ^ 2 ≤ t := by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ht₁)]
  have hu₁ : |u| ≤ 1 := hU.trans (htSq.trans ht₁)
  have hsqrt : |u| ^ (1 / 2 : ℝ) ≤ t := by
    rw [← Real.sqrt_eq_rpow]
    simpa only [Real.sqrt_sq_eq_abs, abs_of_pos ht] using Real.sqrt_le_sqrt hU
  have hsmall : Cbg * |u| ^ (1 / 2 : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_left hsqrt hCbg.le).trans_lt hCt
  have hLead : 1 < Cbg⁻¹ * |u| ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hu₀.le, ← mul_inv]
    exact (one_lt_inv₀ (mul_pos hCbg (Real.rpow_pos_of_pos hu₀ _))).mpr hsmall
  apply Real.log_pos
  exact hLead.trans_le ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hu₀ hu₁ (neg_le_neg hk)) (inv_nonneg.mpr hCbg.le)).trans hγ)

/-- The matching curve is strictly above the diagonal for uniform cone and
perturbation cutoffs. Its point on the initial cone lies on the background edge. -/
theorem o2J2_matching_cutoffs_strict {c Λ : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, E ≤ 1 / 2 ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
        |uIn| ≤ 1 ∧ uIn < uEps ε ∧ uEps ε < 0 ∧
        (∀ u ∈ Icc uIn (uEps ε), (u, vCurve (cEps c ε) Λ u) ∈ b0D uIn) ∧
        (∀ u ∈ Ioc uIn (uEps ε), (u, vCurve (cEps c ε) Λ u) ∈ interior (b0D uIn)) ∧
        (∀ u ∈ Icc uIn (uEps ε), u < vCurve (cEps c ε) Λ u ∧ vCurve (cEps c ε) Λ u < 0) := by
  let R := curveCoeffEps c Λ 0 ^ (-(1 / (c ^ 2 + 1)))
  have hR : 0 < R := by
    dsimp only [R, curveCoeffEps]
    exact Real.rpow_pos_of_pos
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)) _
  let U := min (1 / 2 : ℝ) (R / 2)
  have hU : 0 < U := lt_min (by norm_num) (by positivity)
  have hUR : |U| < R := by
    rw [abs_of_pos hU]
    exact (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨e, he, horder⟩ := exists_smallEps_orderCutoff hΛ hc hUR
  refine ⟨U, hU, min e (1 / 2), lt_min he (by norm_num), min_le_right _ _, ?_⟩
  intro uIn huIn ε hε
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; exact neg_le.mp huIn.1
  have hAbs1 := hAbs.trans (show U ≤ 1 / 2 from min_le_left _ _)
  have huIn1 : -1 < uIn := by
    rw [abs_of_neg huIn.2] at hAbs1
    linarith
  have hbetween := (bn01_between_iff huIn.2 huIn1 hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))
  obtain ⟨hd, hThreshold⟩ := horder ε hε.1
    (hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hThreshold' := (hAbs.trans (le_abs_self U)).trans_lt hThreshold
  have hCurve (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      u < vCurve (cEps c ε) Λ u ∧ vCurve (cEps c ε) Λ u < 0 := by
    rw [← Eps290.vCurveEps_eq_vCurve]
    exact ⟨vCurveEps_gt_u_onInterval hΛ hd huIn.2 hbetween.2 hThreshold' u hu,
      vCurveEps_neg c Λ ε u hΛ hd (hu.2.trans_lt hbetween.2)⟩
  refine ⟨hAbs1.trans (by norm_num), hbetween.1, hbetween.2, ?_, ?_, hCurve⟩
  · intro u hu
    exact ⟨hu.1, (hCurve u hu).1.le, (hCurve u hu).2⟩
  · intro u hu
    let W : Set (ℝ × ℝ) := {q | uIn < q.1} ∩ {q | q.1 < q.2} ∩ {q | q.2 < 0}
    have hOpen : IsOpen W := ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_snd)).inter (isOpen_lt continuous_snd continuous_const)
    have hSub : W ⊆ b0D uIn := fun _ h => ⟨h.1.1.le, h.1.2.le, h.2⟩
    have h := hCurve u ⟨hu.1.le, hu.2⟩
    exact interior_maximal hSub hOpen ⟨⟨hu.1, h.1⟩, h.2⟩

/-- Uniform cutoffs for the closed matching interval and its interior points. -/
theorem o2J2_matching_cutoffs {c Λ : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, E ≤ 1 / 2 ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
        |uIn| ≤ 1 ∧ uIn < uEps ε ∧ uEps ε < 0 ∧
        (∀ u ∈ Icc uIn (uEps ε), (u, vCurve (cEps c ε) Λ u) ∈ b0D uIn) ∧
        (∀ u ∈ Ioc uIn (uEps ε), (u, vCurve (cEps c ε) Λ u) ∈ interior (b0D uIn)) := by
  obtain ⟨U, hU, E, hE, hHalf, hGeometry⟩ := o2J2_matching_cutoffs_strict hc hΛ
  refine ⟨U, hU, E, hE, hHalf, ?_⟩
  intro uIn huIn ε hε
  obtain ⟨hu, hab, hb, hD, hInt, _⟩ := hGeometry uIn huIn ε hε
  exact ⟨hu, hab, hb, hD, hInt⟩

end CriticalCollapse.Cond
