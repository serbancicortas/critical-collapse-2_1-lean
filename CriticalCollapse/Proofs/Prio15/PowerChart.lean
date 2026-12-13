module

public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section

namespace CriticalCollapse.Prio15
open Set Filter Topology B0 Elem DoubleNull
open scoped ContDiff

/-- Analytic helper for Graph node GT-35:
the actual centre chart is smooth at every negative source coordinate. -/
theorem gt35_centreChart_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (b0VGamma n) (Iio 0) := by
  have h : ContDiffOn ℝ ∞ (fun s : ℝ => -((-s) ^ (1 / (2 * (n : ℝ)))))
      (Iio 0) :=
    (contDiffOn_id.neg.rpow_const_of_ne (fun s hs => (neg_pos.mpr hs).ne')).neg
  exact h.congr (fun s hs => by simp [b0VGamma, b0Vchart, abs_of_neg hs])

/-- Analytic helper for Graph node GT-35:
the derivative of V_Gamma(s) has the exact exponent -c^2. -/
theorem gt35_centreChart_hasDerivAt (n : ℕ) (hn : 4 ≤ n) {s : ℝ} (hs : s < 0) :
    HasDerivAt (b0VGamma n)
      ((1 / (2 * (n : ℝ))) * |s| ^ (-(b0c n ^ 2))) s := by
  have h := ((hasDerivAt_abs_neg hs).rpow_const (p := 1 / (2 * (n : ℝ)))
    (Or.inl (abs_pos.mpr hs.ne).ne')).neg
  have he : 1 / (2 * (n : ℝ)) - 1 = -(b0c n ^ 2) := by
    rw [b0Par_c_sq n hn]
    ring
  convert! h using 1
  simp only [he, neg_mul, neg_neg, one_mul]

/-- Analytic helper for Graph node GT-35:
the centre chart sends the half-open source interval into the closed cone. -/
theorem gt35_centreChart_mapsTo {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (hb : 0 ≤ b) :
    MapsTo (b0VGamma n) (Ico a 0) (Icc (b0VGamma n a) b) := by
  intro s hs
  exact ⟨(b0Vchart_le_iff hn (hs.1.trans_lt hs.2) hs.2).mpr hs.1,
    (b0Vchart_neg hs.2).le.trans hb⟩

/-- Analytic helper for Graph node GT-35:
the negative-side model coordinate is C4, with its within derivative
computed from the actual closed-cone derivative of H, including s=a. -/
theorem gt35_negativeCoordinate {n : ℕ} (hn : 4 ≤ n) {a b : ℝ}
    (_ha : a < 0) (hb : 0 < b) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc (b0VGamma n a) b)) :
    ContDiffOn ℝ 4 (fun s => H (b0VGamma n s)) (Ico a 0) ∧
    ∀ s ∈ Ico a 0,
      derivWithin (fun t => H (b0VGamma n t)) (Ico a 0) s =
        derivWithin H (Icc (b0VGamma n a) b) (b0VGamma n s) *
          ((1 / (2 * (n : ℝ))) * |s| ^ (-(b0c n ^ 2))) := by
  have hm := gt35_centreChart_mapsTo (n := n) (a := a) (by omega) hb.le
  have hg : ContDiffOn ℝ 4 (b0VGamma n) (Ico a 0) :=
    ((gt35_centreChart_smooth n).of_le (by simp)).mono (fun _ hs => hs.2)
  refine ⟨hH.comp hg hm, ?_⟩
  intro s hs
  have hdH := (hH.differentiableOn (by norm_num) _ (hm hs)).hasDerivWithinAt
  exact (hdH.comp s (gt35_centreChart_hasDerivAt n hn hs.2).hasDerivWithinAt hm).derivWithin
    (uniqueDiffOn_Ico a 0 _ hs)

/-- Analytic helper for Graph node GT-35:
the actual chart tends to the joining cone from its closed cone interval. -/
theorem gt35_centreChart_endpoint {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : a < 0) (hb : 0 ≤ b) :
    Tendsto (b0VGamma n) (𝓝[<] 0) (𝓝[Icc (b0VGamma n a) b] 0) := by
  have hp := chartExp_pos hn
  have hc : Continuous (b0VGamma n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hp.le)).neg
  have ht : Tendsto (b0VGamma n) (𝓝[<] 0) (𝓝 0) := by
    have hz : b0VGamma n 0 = 0 := by
      change -(|(0 : ℝ)| ^ (1 / (2 * (n : ℝ)))) = 0
      rw [abs_zero, Real.zero_rpow hp.ne', neg_zero]
    simpa only [hz] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ht, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  exact gt35_centreChart_mapsTo hn hb ⟨hs.1.le, hs.2⟩

/-- Analytic helper for Graph node GT-35:
the normalized derivative of h(s)=H(V_Gamma(s)) has a positive finite
limit when H'(0)>0. This derives the asymptotic coefficient from C4
regularity, without assuming the paper's approximate-solution formula. -/
theorem gt35_negativeDerivative_normalized {n : ℕ} (hn : 4 ≤ n) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc (b0VGamma n a) b)) :
    Tendsto (fun s =>
      derivWithin (fun t => H (b0VGamma n t)) (Ico a 0) s /
        |s| ^ (-(b0c n ^ 2))) (𝓝[<] 0)
      (𝓝 (derivWithin H (Icc (b0VGamma n a) b) 0 / (2 * (n : ℝ)))) := by
  have hlen := (b0Vchart_neg (n := n) ha).trans hb
  have h0 : (0 : ℝ) ∈ Icc (b0VGamma n a) b :=
    ⟨(b0Vchart_neg ha).le, hb.le⟩
  have hd := hH.continuousOn_derivWithin (uniqueDiffOn_Icc hlen) (by norm_num)
  have ht := ((hd 0 h0).tendsto.comp
    (gt35_centreChart_endpoint (n := n) (by omega) ha hb.le)).div_const (2 * (n : ℝ))
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  rw [(gt35_negativeCoordinate hn ha hb hH).2 s ⟨hs.1.le, hs.2⟩]
  have hp : |s| ^ (-(b0c n ^ 2)) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hs.2.ne) _).ne'
  dsimp only [Function.comp_apply]
  field_simp

/-- Analytic helper for Graph node GT-35:
strict positivity of the closed-cone H derivative at V=0 implies the
divergence of the negative-side model derivative h' at s=0. -/
theorem gt35_negativeDerivative_atTop {n : ℕ} (hn : 4 ≤ n) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc (b0VGamma n a) b))
    (hpos : 0 < derivWithin H (Icc (b0VGamma n a) b) 0) :
    Tendsto (derivWithin (fun t => H (b0VGamma n t)) (Ico a 0))
      (𝓝[<] 0) atTop := by
  have hN : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hp : -(b0c n ^ 2) < 0 := by nlinarith [b0Par_c_pos n hn]
  have ht := tendsto_rpow_neg_nhdsGT_zero hp
  have habs : Tendsto (fun s : ℝ => |s|) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_abs_nhdsNE_zero.mono_left (nhdsWithin_mono 0 (fun s hs => hs.ne))
  have hm := (gt35_negativeDerivative_normalized hn ha hb hH).pos_mul_atTop
    (div_pos hpos hN) (ht.comp habs)
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hz : |s| ^ (-(b0c n ^ 2)) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hs.ne) _).ne'
  exact div_mul_cancel₀ _ hz

end CriticalCollapse.Prio15
