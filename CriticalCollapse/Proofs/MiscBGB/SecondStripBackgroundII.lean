module

public import CriticalCollapse.Proofs.MiscBGB.BackgroundSlopeTransfer
public import CriticalCollapse.Proofs.MiscBGB.FirstStripUniformGeometry

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData

/-- S2-K20 source window (BDFAM-CLOSE section 2.6): on the actual
negative second strip its background outgoing coordinate is bounded by
the sharp source width. The terminal curve width and u cutoff imply
this directly, with one coefficient before epsilon and the cone. -/
theorem secondStrip_uniform_source_width {n : ℕ} (hn : 4 ≤ n)
    {c Lambda : ℝ} (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ B ≥ (1 : ℝ), ∀ eps u v : ℝ, 0 < eps → eps ≤ 1 / 16 →
      u ≤ Elem.uEps eps → v < 0 → vCurveEps c Lambda eps (Elem.uEps eps) ≤ v →
      |B0.b0Vchart n v| ≤ B * |u| ^ ((c ^ 2 + 2) / (2 * (n : ℝ))) := by
  obtain ⟨Z,_,H⟩ := firstStrip_uniform_source_width hn hc hLambda
  refine ⟨max 1 Z,le_max_left _ _,?_⟩
  intro eps u v he he16 hu hv hlo
  have hT := Elem.uEps_neg he
  have hu0 := hu.trans_lt hT
  have hTU : |Elem.uEps eps| ≤ |u| := by
    rw [abs_of_neg hT,abs_of_neg hu0]
    exact neg_le_neg hu
  have h := H eps (Elem.uEps eps) v he he16 le_rfl hv hlo
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact h.trans (mul_le_mul (le_max_right _ _)
    (Real.rpow_le_rpow (abs_nonneg _) hTU (by positivity)) (by positivity)
    (zero_le_one.trans (le_max_left _ _)))

/-- S2-K20 on the actual Region II portion of the second strip
(BDFAM-CLOSE section 2.6): all sharp background slopes and both
requested weakenings hold in the complete negative background chart.
The source window provides the sharp width internally. -/
theorem bgCommon_secondStrip_regionII_slopes {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
    ∃ C > 0, ∀ eps uIn : ℝ, 0 < eps → eps ≤ 1 / 16 → uIn ∈ Ico (-U) 0 →
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hLambda uIn
      let r := bgCommonRadius hn hLambda uIn
      let phi := bgCommonScalar hn hLambda uIn
      ∀ u v : ℝ, u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps (b0c n) Lambda eps (Elem.uEps eps) ≤ v →
        (u,v) ∈ B0.regionII n Lambda uIn →
        let p := B0.toUV n (u,v)
        (∀ q : KFamily,
          |partialV D (q.value D O r phi) p| ≤ C * |u| ^ (-12 : ℝ) ∧
          |partialV D (q.value D O r phi) p| ≤ C * |u| ^ (-20 : ℝ) ∧
          |partialV D (q.value D O r phi) p| ≤ C * |u| ^ (-100 : ℝ)) ∧
        |partialV D (KFamily.value .radialNull D O r phi) p| ≤ C * |u| ^ (-8 : ℝ) := by
  obtain ⟨B,hB,HB⟩ := secondStrip_uniform_source_width hn (b0Par_c_sq n hn) hLambda
  obtain ⟨U,hU,hU1,hUS,C,hC,H⟩ := bgCommon_regionII_slopes hn hLambda B hB
  refine ⟨U,hU,hU1,hUS,C,hC,?_⟩
  intro eps uIn he he16 huIn D O r phi u v hu hlo hp p
  have hwidth := HB eps u v he he16 hu.2 hp.2.2.2 hlo
  have h : p ∈ B0.toUV n '' B0.regionII n Lambda uIn := ⟨(u,v),hp,rfl⟩
  obtain ⟨hFamilies,hRadialNull⟩ := H uIn huIn p h hwidth
  have hu0 := hu.2.trans_lt (Elem.uEps_neg he)
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [hu.1,huIn.1,hU1]
  have huP := abs_pos.mpr hu0.ne
  have h20 : |u| ^ (-12 : ℝ) ≤ |u| ^ (-20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge huP hu1 (by norm_num)
  have h100 : |u| ^ (-12 : ℝ) ≤ |u| ^ (-100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge huP hu1 (by norm_num)
  refine ⟨fun q => ⟨hFamilies q,(hFamilies q).trans
    (mul_le_mul_of_nonneg_left h20 hC.le),(hFamilies q).trans
    (mul_le_mul_of_nonneg_left h100 hC.le)⟩,hRadialNull⟩

end CriticalCollapse.MiscBGB
