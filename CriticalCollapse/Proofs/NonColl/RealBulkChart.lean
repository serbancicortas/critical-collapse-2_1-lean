module

public import CriticalCollapse.Proofs.NonColl.RealCovariance
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory Filter Topology RiiX2 Riixi300

private theorem realInverseChart_hasDerivAt {m W : ℝ} (hW : W < 0) :
    HasDerivAt (inverseVChart m) (2 * m * |W| ^ (2 * m - 1)) W := by
  have h₀ : 0 < -W := neg_pos.mpr hW
  have hd := (((hasDerivAt_id W).neg).rpow_const (p := 2 * m) (Or.inl h₀.ne')).neg
  change HasDerivAt (fun t : ℝ => -(-t) ^ (2 * m))
    (-(-1 * (2 * m) * (-W) ^ (2 * m - 1))) W at hd
  have he : inverseVChart m =ᶠ[𝓝 W] fun t => -(-t) ^ (2 * m) := by
    filter_upwards [Iio_mem_nhds hW] with t ht
    simp only [inverseVChart, abs_of_neg ht]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [abs_of_neg hW]
  convert hd using 1
  ring

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, source L.1418 and L.1598–1604):
the literal double integral on the compact negative-v bootstrap rectangle
equals the real outgoing-chart integral with the source Jacobian. -/
theorem l94Audit_realBulkChart {m c Λ uIn u v : ℝ}
    (hm : 0 < m) (hc : c ≠ 0) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (regionIIBoot c Λ uIn u v)) :
    (∫ t in u..uCurve c Λ v, ∫ s in vCurve c Λ t..v, F (t,s)) =
      ∫ t in u..uCurve c Λ (inverseVChart m (l94VChart m v)),
        ∫ W in l94VChart m (vCurve c Λ t)..l94VChart m v,
          2 * m * |W| ^ (2 * m - 1) * F (t,inverseVChart m W) := by
  let χ := l94Audit_realChartDiffeomorphism hm 1
  have hv : v < 0 := hp.2.2.2
  have hu : u < 0 := hp.2.1
  have hs := uCurve_neg_of_neg hc hΛ hv
  have hut := (vCurve_le_iff_le_uCurve hc hΛ hu hv).1 hp.2.2.1
  have hb : (u,v) ∈ regionIIBoot c Λ uIn u v := ⟨hp, le_rfl, hut, le_rfl⟩
  rw [χ.leftInvOn hv]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hut] at ht
  have ht0 := ht.2.trans_lt hs
  have hct := vCurve_neg_of_neg hc hΛ ht0
  have hctv := (vCurve_le_iff_le_uCurve hc hΛ ht0 hv).2 ht.2
  let a := l94VChart m (vCurve c Λ t)
  let b := l94VChart m v
  have hab : a ≤ b := χ.strictMonoOn.monotoneOn hct hv hctv
  have haa : inverseVChart m a = vCurve c Λ t := χ.leftInvOn hct
  have hbb : inverseVChart m b = v := χ.leftInvOn hv
  have ha0 : a < 0 := χ.mapsTo hct
  have hb0 : b < 0 := χ.mapsTo hv
  have hder (W : ℝ) (hW : W ∈ uIcc a b) :
      HasDerivAt (inverseVChart m) (2 * m * |W| ^ (2 * m - 1)) W := by
    rw [uIcc_of_le hab] at hW
    exact realInverseChart_hasDerivAt (hW.2.trans_lt hb0)
  have hj : ContinuousOn (fun W : ℝ => 2 * m * |W| ^ (2 * m - 1)) (uIcc a b) := by
    apply continuousOn_const.mul
    apply continuous_abs.continuousOn.rpow_const
    intro W hW
    rw [uIcc_of_le hab] at hW
    exact Or.inl (abs_ne_zero.mpr (hW.2.trans_lt hb0).ne)
  have hsl : ContinuousOn (fun s => F (t,s)) (Icc (vCurve c Λ t) v) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs' => mem_regionIIBoot_of_segment hc hΛ hv hb ht hs')
  have hmap : (inverseVChart m) '' (uIcc a b) ⊆ Icc (vCurve c Λ t) v := by
    rintro _ ⟨W, hW, rfl⟩
    rw [uIcc_of_le hab] at hW
    have hW0 := hW.2.trans_lt hb0
    have hmono := χ.symm.strictMonoOn.monotoneOn
    exact ⟨haa ▸ hmono ha0 hW0 hW.1, hbb ▸ hmono hW0 hb0 hW.2⟩
  have H := intervalIntegral.integral_comp_mul_deriv' hder hj (hsl.mono hmap)
  rw [haa,hbb] at H
  change (∫ s in vCurve c Λ t..v, F (t,s)) =
    ∫ W in a..b, 2 * m * |W| ^ (2 * m - 1) * F (t,inverseVChart m W)
  rw [← H]
  apply intervalIntegral.integral_congr
  intro W _
  exact mul_comm _ _

/-- Graph node L94-AUDIT (L1294-CLOSE §0 and §3.2):
the matching curve in the actual outgoing chart has the required exact
real-power formula. Its exponent is the source (2-alpha). -/
theorem l94Audit_realChartCurve {c Λ t : ℝ} (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hΛ : Λ < 0) (ht : t < 0) :
    let m := 1 / (2 * (1 - c ^ 2))
    l94VChart m (vCurve c Λ t) =
      -(Riid288.curveK c Λ ^ (1 - c ^ 2) * |t| ^ (2 - alphaC c)) := by
  intro m
  have hq := sq_pos_of_ne_zero hc
  have hK := Riid288.curveK_pos c hΛ
  have hX := abs_pos.mpr ht.ne
  have hm : 1 / (2 * m) = 1 - c ^ 2 := by
    dsimp [m]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
  rw [l94VChart, hm, Riid288.vCurve_eq hq, abs_neg, abs_of_nonneg (by positivity),
    Real.mul_rpow hK.le (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
  congr 3
  unfold alphaC
  ring

end CriticalCollapse.NonColl
