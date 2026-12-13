module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MiscBGB Elem Gt36 NCData Ri211

/-- Graph node O2-D2 (RR-63D-64C1 §3.4): the absolute lower outgoing
radius bound on the actual standing background, across the Region I/II
seam. In Region I the outgoing scale dominates by the enlarged-region
inequality. In Region II the bound is a row of the full physical
background theorem. -/
theorem o2D2_backgroundOutgoingLower {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ E > 0, E ≤ 1 / 16 ∧ ∃ L > 0, ∀ ε uIn : ℝ,
      0 < ε → ε ≤ E → uIn ∈ Ico (-U) 0 →
      ∀ u v : ℝ, u ∈ Icc uIn (Elem.uEps ε) →
        vCurveEps (b0c n) Λ ε u ≤ v →
        v ≤ vCurveEps (b0c n) Λ ε (Elem.uEps ε) →
        let D := B0.toUV n '' B0.b0D uIn
        let r := bgCommonRadius hn hΛ uIn
        let p : ℝ × ℝ := (u, B0.b0Vchart n v)
        L * (|u| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV D r p := by
  obtain ⟨_, _, UI, hUI, hUI1, hUIS, hI⟩ := bgSource_regionI_bounds hn hΛ
  obtain ⟨US, hUS, _, E, hE, hE1, hsplit⟩ :=
    iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hΛ
  let U := min UI (min US (u9SourceCutoff hn hΛ))
  have hU : 0 < U := lt_min hUI (lt_min hUS (u9SourceCutoff_spec hn hΛ).1)
  have hUI' : U ≤ UI := min_le_left _ _
  have hUS' : U ≤ US := (min_le_right _ _).trans (min_le_left _ _)
  have hU9 : U ≤ u9SourceCutoff hn hΛ := (min_le_right _ _).trans (min_le_right _ _)
  let K := (4 : ℝ) ^ (zC (b0c n) - 1) * |Λ| ^ (1 / b0c n ^ 2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let C := bgSourceCoefficient hn hΛ
  have hC : 0 < C := bgSourceCoefficient_pos hn hΛ
  let L := min (n / (2 * (K⁻¹ + 1))) C⁻¹
  have hL : 0 < L := lt_min (by positivity) (inv_pos.mpr hC)
  have hU1 : U ≤ 1 := hUI'.trans hUI1
  have hSource : U ≤ bgSourceCutoff hn hΛ := hUI'.trans hUIS
  refine ⟨U, hU, hU1, hSource, E, hE, hE1, L, hL, ?_⟩
  intro ε uIn hε hεE huIn u v hu hvlo hvhi D r p
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huIn.1, hSource], huIn.2⟩
  have hs := hsplit ε uIn u v hε hεE (hcut.trans hUS') hu hvlo hvhi
  rcases hs.1 with hpI | hpII
  · have hRaw := hs.2 hpI
    have hv : v < 0 := (bgSource_regionI_subset hn hΛ uIn hRaw).2.2
    let y := |B0.b0Vchart n v|
    let X := |u| ^ (b0c n ^ 2 + 2)
    let Y := y ^ (2 * (n : ℝ) - 1)
    have hv1 : |v| ≤ 1 := by
      rw [abs_of_neg hv]
      have hh : u ≤ v := hpI.2.2.1
      linarith only [hh, hu.1, huIn.1, hU1]
    have hy : 0 < y := abs_pos.mpr (B0.b0Vchart_neg hv).ne
    have hy1 : y ≤ 1 := by
      change |- |v| ^ (1 / (2 * (n : ℝ)))| ≤ 1
      rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _) hv1 (by positivity)
    have hpow : |v| = Y * y := by
      rw [← (background_chart_nat_weights hn hv).1, ← Real.rpow_natCast,
        Nat.cast_mul, Nat.cast_ofNat]
      change y ^ (2 * (n : ℝ)) = y ^ (2 * (n : ℝ) - 1) * y
      calc
        _ = y ^ ((2 * (n : ℝ) - 1) + 1) := by ring_nf
        _ = _ := by rw [Real.rpow_add hy, Real.rpow_one]
    have hXY : X ≤ K⁻¹ * Y := by
      have hRaw' : K * X ≤ |v| := by
        rw [abs_of_neg hv]
        have hh := hRaw.2.2.2
        change v ≤ -(K * X) at hh
        linarith only [hh]
      calc
        X = K⁻¹ * (K * X) := by field_simp
        _ ≤ K⁻¹ * (Y * y) := by rw [← hpow]; gcongr
        _ ≤ K⁻¹ * Y := by
          gcongr
          exact mul_le_of_le_one_right (Real.rpow_nonneg hy.le _) hy1
    have hsol := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
    have hJet := (bgCommon_regionI_pullback_partials hn hΛ uIn huS
      (hcut.trans hU9) (hsol.2.2.2.1.of_le (by norm_num)) (u,v) hRaw).2
    change partialV D r p = (2 * (n : ℝ) * Y) *
      partialV (regionK (b0c n ^ 2) K uIn) (bgSourceRadius hn hΛ uIn) (u,v) at hJet
    have hrv := (hI uIn huIn.2 (hcut.trans hUI') (u,v) hRaw).1
    change L * (X + Y) ≤ partialV D r p
    rw [hJet]
    calc
      L * (X + Y) ≤ (n / (2 * (K⁻¹ + 1))) * ((K⁻¹ + 1) * Y) := by
        apply mul_le_mul (min_le_left _ _) _ (by positivity) (by positivity)
        linarith only [hXY]
      _ = (2 * (n : ℝ) * Y) * (1 / 4) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrv (by positivity)
  · have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
    have hexp : 1 + alphaC (b0c n) / b0c n ^ 2 = b0c n ^ 2 + 2 := by
      rw [alphaC, mul_div_cancel_left₀ _ hc.ne']
      ring
    have hreg : B0.regionII n Λ uIn = CriticalCollapse.regionII (b0c n) Λ uIn := by
      simp only [B0.regionII, CriticalCollapse.regionII, Elem.b0vC, Elem.b0K, Elem.b0z,
        zC, hexp, neg_mul]
    have hp : p ∈ B0.toUV n '' B0.regionII n Λ uIn :=
      ⟨(u,v), by rwa [hreg], rfl⟩
    rw [(bgCommon_regionII_partials hn hΛ uIn huS p hp).2.1]
    have hh := (bgSource_spec hn hΛ uIn huS).2.1.2.2.2.2.2.1 p hp
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))).trans hh.2.2.1

end CriticalCollapse.O2Chain
