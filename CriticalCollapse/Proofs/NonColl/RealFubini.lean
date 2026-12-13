module

public import CriticalCollapse.Proofs.NonColl.RealCovariance
public import CriticalCollapse.Proofs.Rii283.BootstrapAPI
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull Rii283 RiiX2 Riixi300

private theorem integral_indicator_interval {a b A B : ℝ} (ha : A ≤ a) (hab : a ≤ b) (hb : b ≤ B)
    {f g : ℝ → ℝ} (he : ∀ t ∈ Ioc A B, g t = (Ioc a b).indicator f t) :
    (∫ t in A..B, g t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le (ha.trans (hab.trans hb)), intervalIntegral.integral_of_le hab]
  rw [setIntegral_congr_fun measurableSet_Ioc he, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc ha hb)]

private theorem realFubiniCurved {u s V : ℝ} {a b : ℝ → ℝ}
    (hus : u ≤ s) (haV : a u ≤ V)
    (ha : Continuous a) (ham : MonotoneOn a (Icc u s))
    (hbV : b V = s) (hb : ∀ W ∈ Icc (a u) V, b W ∈ Icc u s)
    (he : ∀ t ∈ Icc u s, ∀ W ∈ Icc (a u) V, a t ≤ W ↔ t ≤ b W)
    {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {p | p.1 ∈ Icc u s ∧ p.2 ∈ Icc (a p.1) V}) :
    IntervalIntegrable (fun W => ∫ t in u..b W, F (t,W)) volume (a u) V ∧
    IntervalIntegrable (fun t => ∫ W in a t..V, F (t,W)) volume u s ∧
    (∫ W in a u..V, ∫ t in u..b W, F (t,W)) =
      ∫ t in u..s, ∫ W in a t..V, F (t,W) := by
  let D : Set (ℝ × ℝ) := {p | p.1 ∈ Icc u s ∧ p.2 ∈ Icc (a p.1) V}
  let B := Icc u s ×ˢ Icc (a u) V
  let G := D.indicator F
  have hDsub (p : ℝ × ℝ) (hp : p ∈ D) : p ∈ B :=
    ⟨hp.1, (ham ⟨le_rfl,hus⟩ hp.1 hp.1.1).trans hp.2.1, hp.2.2⟩
  have hd : IsCompact D := by
    have hc : IsCompact (B ∩ {p : ℝ × ℝ | a p.1 ≤ p.2}) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (ha.comp continuous_fst) continuous_snd)
    have heq : D = B ∩ {p : ℝ × ℝ | a p.1 ≤ p.2} := by
      ext p
      exact ⟨fun hp => ⟨hDsub p hp, hp.2.1⟩, fun hp => ⟨hp.1.1, hp.2, hp.1.2.2⟩⟩
    exact heq ▸ hc
  have hG : Integrable G (volume : Measure (ℝ × ℝ)) :=
    (hF.integrableOn_compact hd).integrable_indicator hd.measurableSet
  have hInt : Integrable G
      ((volume.restrict (Ioc u s)).prod (volume.restrict (Ioc (a u) V))) := by
    rw [Measure.prod_restrict]
    exact hG.integrableOn
  have hsecU (W : ℝ) (hW : W ∈ Ioc (a u) V) :
      (∫ t in Ioc u s, G (t,W)) = ∫ t in u..b W, F (t,W) := by
    have hW' : W ∈ Icc (a u) V := Ioc_subset_Icc_self hW
    have hbW := hb W hW'
    rw [← intervalIntegral.integral_of_le hus]
    refine integral_indicator_interval le_rfl hbW.1 hbW.2 (fun t ht => ?_)
    have ht' := Ioc_subset_Icc_self ht
    by_cases h : t ≤ b W
    · have hmem : (t,W) ∈ D := ⟨ht', (he t ht' W hW').2 h, hW.2⟩
      simp [G, indicator_of_mem hmem, indicator_of_mem (show t ∈ Ioc u (b W) from ⟨ht.1,h⟩)]
    · have hmem : (t,W) ∉ D := fun hx => h ((he t ht' W hW').1 hx.2.1)
      simp [G, indicator_of_notMem hmem, indicator_of_notMem
        (show t ∉ Ioc u (b W) from fun hx => h hx.2)]
  have hsecV (t : ℝ) (ht : t ∈ Ioc u s) :
      (∫ W in Ioc (a u) V, G (t,W)) = ∫ W in a t..V, F (t,W) := by
    have ht' := Ioc_subset_Icc_self ht
    have hle := ham ⟨le_rfl,hus⟩ ht' ht.1.le
    have hright : a t ≤ V :=
      (he t ht' V ⟨haV,le_rfl⟩).2 (by simpa [hbV] using ht.2)
    rw [← intervalIntegral.integral_of_le haV]
    have val :
        (∫ W in a u..V, G (t,W)) =
          ∫ W in a u..V, (Ioc (a t) V).indicator (fun v => F (t,v)) W := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne (a t)] with W hne hW
      rw [uIoc_of_le haV] at hW
      by_cases hw : a t < W
      · have hm : (t,W) ∈ D := ⟨ht',hw.le,hW.2⟩
        simp [G, indicator_of_mem hm, indicator_of_mem (show W ∈ Ioc (a t) V from ⟨hw,hW.2⟩)]
      · have hn : (t,W) ∉ D := fun hx => hw (lt_of_le_of_ne hx.2.1 hne.symm)
        simp [G, indicator_of_notMem hn, indicator_of_notMem (show W ∉ Ioc (a t) V from fun hx => hw hx.1)]
    exact val.trans (integral_indicator_interval hle hright le_rfl (fun _ _ => rfl))
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le haV, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hInt.integral_prod_right.congr ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hsecU))
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hus, integrableOn_Icc_iff_integrableOn_Ioc]
    exact hInt.integral_prod_left.congr ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hsecV))
  · rw [intervalIntegral.integral_of_le haV, intervalIntegral.integral_of_le hus,
      setIntegral_congr_fun measurableSet_Ioc (fun W hW => (hsecU W hW).symm),
      setIntegral_congr_fun measurableSet_Ioc (fun t ht => (hsecV t ht).symm)]
    exact (integral_integral_swap (f := fun t W => G (t,W)) hInt).symm

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2–3.4, source L.1496 and L.1598–1604):
on each real-coordinate compact Region II rectangle, the two iterated forms
of the bulk integral agree and both marginals are integrable. The integration
carrier is the actual outgoing coordinate image of the source rectangle. -/
theorem l94Audit_realFubini {m c Λ uIn u v : ℝ}
    (hm : 0 < m) (hc : c ≠ 0) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn)
    {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F ((fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) ''
      regionIIUVRect c Λ uIn u v)) :
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let V := l94VChart m v
    IntervalIntegrable (fun W => ∫ t in u..b W, F (t,W)) volume (a u) V ∧
    IntervalIntegrable (fun t => ∫ W in a t..V, F (t,W)) volume u (b V) ∧
    (∫ W in a u..V, ∫ t in u..b W, F (t,W)) =
      ∫ t in u..b V, ∫ W in a t..V, F (t,W) := by
  intro a b V
  let χ := l94Audit_realChartDiffeomorphism hm 1
  have hv : v < 0 := hp.2.2.2
  have hu : u < 0 := hp.2.1
  have hvC (t : ℝ) (ht : t < 0) : vCurve c Λ t < 0 := vCurve_neg_of_neg hc hΛ ht
  have hs : uCurve c Λ v < 0 := uCurve_neg_of_neg hc hΛ hv
  have hbas : b V = uCurve c Λ v := congrArg (uCurve c Λ) (χ.leftInvOn hv)
  have hus : u ≤ b V := hbas ▸ (vCurve_le_iff_le_uCurve hc hΛ hu hv).1 hp.2.2.1
  have hVn : V < 0 := χ.mapsTo hv
  have hvc : vCurve c Λ u ≤ v := hp.2.2.1
  have haV : a u ≤ V := χ.strictMonoOn.monotoneOn (hvC _ hu) hv hvc
  have htn {t : ℝ} (ht : t ∈ Icc u (b V)) : t < 0 :=
    ht.2.trans_lt (hbas ▸ hs)
  have hWn {W : ℝ} (hW : W ∈ Icc (a u) V) : W < 0 := hW.2.trans_lt hVn
  have he (t : ℝ) (ht : t ∈ Icc u (b V)) (W : ℝ) (hW : W ∈ Icc (a u) V) :
      a t ≤ W ↔ t ≤ b W := by
    have hw : inverseVChart m W < 0 := χ.symm.mapsTo (hWn hW)
    change l94VChart m (vCurve c Λ t) ≤ W ↔ t ≤ uCurve c Λ (inverseVChart m W)
    rw [← (vCurve_le_iff_le_uCurve hc hΛ (htn ht) hw),
      ← χ.strictMonoOn.le_iff_le (hvC _ (htn ht)) hw, χ.rightInvOn (hWn hW)]
  have hb (W : ℝ) (hW : W ∈ Icc (a u) V) : b W ∈ Icc u (b V) := by
    have hbW : b W < 0 := uCurve_neg_of_neg hc hΛ (χ.symm.mapsTo (hWn hW))
    have hW' : vCurve c Λ (b W) = inverseVChart m W :=
      Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ (χ.symm.mapsTo (hWn hW))
    have hbwV : vCurve c Λ (b W) ≤ v := by
      rw [← χ.strictMonoOn.le_iff_le (hvC _ hbW) hv, hW', χ.rightInvOn (hWn hW)]
      exact hW.2
    exact ⟨(he u ⟨le_rfl,hus⟩ W hW).1 hW.1, hbas ▸
      (vCurve_le_iff_le_uCurve hc hΛ hbW hv).1 hbwV⟩
  have hvcct : Continuous (vCurve c Λ) := by
    unfold vCurve
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by
      rw [Riid288.one_add_alphaC_div_sq (sq_pos_of_ne_zero hc)]
      positivity)))).neg
  have ha : Continuous a :=
    ((continuous_abs.rpow_const (fun _ => Or.inr (by positivity : 0 ≤ 1 / (2 * m)))).neg).comp hvcct
  have ham : MonotoneOn a (Icc u (b V)) := by
    intro t ht s hss hts
    apply χ.strictMonoOn.monotoneOn (hvC _ (htn ht)) (hvC _ (htn hss))
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc), Riid288.vCurve_eq (sq_pos_of_ne_zero hc),
      neg_le_neg_iff]
    apply mul_le_mul_of_nonneg_left _ (Riid288.curveK_pos c hΛ).le
    apply Real.rpow_le_rpow (abs_nonneg _)
    · rw [abs_of_neg (htn ht), abs_of_neg (htn hss)]
      linarith only [hts]
    · positivity
  apply realFubiniCurved hus haV ha ham rfl hb he (hF.mono ?_)
  intro p hp'
  have hw : p.2 < 0 := hp'.2.2.trans_lt hVn
  have htv : inverseVChart m p.2 < 0 := χ.symm.mapsTo hw
  have hlow : vCurve c Λ p.1 ≤ inverseVChart m p.2 := by
    rw [← χ.strictMonoOn.le_iff_le (hvC _ (htn hp'.1)) htv, χ.rightInvOn hw]
    exact hp'.2.1
  have hhigh : inverseVChart m p.2 ≤ v := by
    rw [← χ.strictMonoOn.le_iff_le htv hv, χ.rightInvOn hw]
    exact hp'.2.2
  refine ⟨(p.1,inverseVChart m p.2), ?_, Prod.ext rfl (χ.rightInvOn hw)⟩
  rw [regionIIUVRect_eq_sourceSet]
  exact ⟨⟨hp.1.trans hp'.1.1, htn hp'.1, hlow, htv⟩, hp'.1.1, hbas ▸ hp'.1.2, hhigh⟩

end CriticalCollapse.NonColl
