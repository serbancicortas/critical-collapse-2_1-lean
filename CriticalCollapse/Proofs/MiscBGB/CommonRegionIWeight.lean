module

public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.MiscBGB.ActualRegionIWeight

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211

/-- IIF-GAM actual common-chart Region I W bound (II-F-CLOSE
section 5): the complete U9 source and the exact common-chart chain rule
transfer the raw lower-Jacobian estimate to the actual background.
One coefficient/cutoff precedes the initial cone and outgoing point. -/
theorem bgCommon_regionI_W_bound {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hΛ uIn
      let r := bgCommonRadius hn hΛ uIn
      ∀ p ∈ B0.toUV n '' regionK (b0c n ^ 2)
          ((4 : ℝ) ^ (zC (b0c n)-1) * |Λ| ^ (1 / b0c n ^ 2)) uIn,
        O p / partialV D r p * r p / partialV D r p ≤
          C * |p.1| ^ (b0c n ^ 2+1) /
            (|p.1| ^ (b0c n ^ 2+2) + |p.2| ^ (2*(n:ℝ)-1))^2 := by
  obtain ⟨C,hC,U0,hU0,hU01,hU0S,H⟩ := bgSource_regionI_W_bound hn hΛ
  let U := min U0 (u9SourceCutoff hn hΛ)
  have hU : 0 < U := lt_min hU0 (u9SourceCutoff_spec hn hΛ).1
  have hUU : U ≤ U0 := min_le_left _ _
  have hU9 : U ≤ u9SourceCutoff hn hΛ := min_le_right _ _
  refine ⟨C,hC,U,hU,hUU.trans hU01,hUU.trans hU0S,?_⟩
  intro uIn huIn hcut D O r p hp
  obtain ⟨q,hq,rfl⟩ := hp
  let R := regionK (b0c n ^ 2)
    ((4 : ℝ) ^ (zC (b0c n)-1) * |Λ| ^ (1 / b0c n ^ 2)) uIn
  have hK : 0 < (4 : ℝ) ^ (zC (b0c n)-1) * |Λ| ^ (1 / b0c n ^ 2) := by
    have := abs_pos.mpr hΛ.ne
    positivity
  have hsub : R ⊆ B0.b0D uIn := by
    intro z hz
    refine ⟨hz.1,hz.2.2.1,?_⟩
    exact hz.2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hz.2.1.ne) _)))
  have hqD := hsub hq
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 := by
    refine ⟨?_,huIn⟩
    have hh := hcut.trans (hUU.trans hU0S)
    rw [abs_of_neg huIn] at hh
    linarith only [hh]
  have hsol := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
  have hparam := u9Source_parameter (Lambda := Λ) hn (b0Par_c_sq n hn)
  have hselected := u9Source_spec hn hΛ hparam huIn (hcut.trans hU9)
  have hUR : UniqueDiffOn ℝ R := (hselected.1 2 le_rfl).2.1
  have hrv := Model2.partialV_subset hsub hUR hq
    (hsol.2.2.2.1.differentiableOn (by norm_num) q hqD)
  have hchain := (bgCommon_pullback_partials hn hΛ uIn huS
    (hsol.2.2.2.1.of_le (by norm_num)) q hqD).2
  let J := 2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1)
  have hJ : 0 < J := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hv := B0.b0Vchart_neg (n := n) hqD.2.2
    exact mul_pos (mul_pos (by norm_num) hnR)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hi := (background_power_chart 3 hn).leftInvOn hqD.2.2
  have hO : O (B0.toUV n q) = J * bgSourceLapse hn hΛ uIn q := by
    change bgCommonLapse hn hΛ uIn (B0.toUV n q) = _
    rw [bgCommon_lapse_eq hn hΛ uIn _ (B0.b0Vchart_neg hqD.2.2)]
    change J * bgSourceLapse hn hΛ uIn (q.1,B0.b0vOfV n (B0.b0Vchart n q.2)) = _
    rw [hi]
  have hr : r (B0.toUV n q) = bgSourceRadius hn hΛ uIn q := by
    change bgSourceRadius hn hΛ uIn (q.1,B0.b0vOfV n (B0.b0Vchart n q.2)) = _
    rw [hi]
  have hv : partialV D r (B0.toUV n q) = J * partialV R (bgSourceRadius hn hΛ uIn) q := by
    change partialV D (fun z => bgSourceRadius hn hΛ uIn (z.1,B0.b0vOfV n z.2)) _ = _
    rw [hchain,← hrv]
    rfl
  rw [hO,hr,hv,mul_div_mul_left _ _ hJ.ne']
  have hW := H uIn huIn (hcut.trans hUU) q hq
  dsimp only [J]
  change bgSourceLapse hn hΛ uIn q / partialV R (bgSourceRadius hn hΛ uIn) q *
    bgSourceRadius hn hΛ uIn q /
      (2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1) * partialV R (bgSourceRadius hn hΛ uIn) q) ≤
    C * |q.1|^(b0c n ^ 2+1) /
      (|q.1|^(b0c n ^ 2+2) + |B0.b0Vchart n q.2|^(2*(n:ℝ)-1))^2
  rw [background_chart_power_weight hn q.2]
  exact hW

end CriticalCollapse.MiscBGB
