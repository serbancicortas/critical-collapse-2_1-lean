module

public import CriticalCollapse.Proofs.B03265.ThirdCompact

@[expose] public section
namespace CriticalCollapse.B03265
open Set Filter Topology YClass Core239 GAb1

/-- Graph node C3-CT-MAIN/route-banach, fixed-point step
(494): an endomorphism of the
source third-order ball which is a half-contraction in the source
C¹,beta norm has a fixed trace in that same third-order ball.
This is the abstract step; PDE invariance is a separate obligation. -/
theorem thirdTraceBall_fixedPoint {β δ K K3 a : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (hK3 : 0 ≤ K3)
    (hne : (thirdTraceBall β δ K K3 a).Nonempty)
    (T : {F // F ∈ thirdTraceBall β δ K K3 a} →
      {F // F ∈ thirdTraceBall β δ K K3 a})
    (hctr : ∀ F G, sourceC1HolderNorm β δ (fun x => (T F).1 x - (T G).1 x) ≤
      1/2*sourceC1HolderNorm β δ (fun x => F.1 x - G.1 x)) :
    ∃ F : {F // F ∈ thirdTraceBall β δ K K3 a}, EqOn F.1 (T F).1 (Icc 0 δ) := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne
  let f : ℕ → {F // F ∈ thirdTraceBall β δ K K3 a} := fun n => (T^[n]) ⟨f₀, hf₀⟩
  have hs (n : ℕ) : f (n + 1) = T (f n) := Function.iterate_succ_apply' T n _
  let A := sourceC1HolderNorm β δ (fun x => (T (f 0)).1 x - (f 0).1 x)
  have hb : ∀ n, sourceC1HolderNorm β δ (fun x => (T (f n)).1 x - (f n).1 x) ≤
      (1 / 2 : ℝ) ^ n * A := by
    intro n
    induction n with
    | zero => simp [A]
    | succ n ih =>
      calc _ ≤ 1 / 2 * sourceC1HolderNorm β δ (fun x => (f (n + 1)).1 x - (f n).1 x) :=
          by simpa only [hs n] using hctr (f (n + 1)) (f n)
        _ ≤ 1 / 2 * ((1 / 2 : ℝ) ^ n * A) := by
          rw [hs n]
          exact mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hr : Tendsto (fun n => sourceC1HolderNorm β δ
      (fun x => (T (f n)).1 x - (f n).1 x)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => Ctr220.sourceC1HolderNorm_nonneg) hb
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const A
  obtain ⟨σ, g, hσ, hg, hl⟩ := thirdTraceBall_compact hδ hδ1 hβ hβ1 hK3 (fun n => (f n).2)
  let G : {F // F ∈ thirdTraceBall β δ K K3 a} := ⟨g, hg⟩
  have hlN := sourceNorm_tendsto hδ hδ1 hβ.le hβ1
    (fun n => (f (σ n)).2.1.1.1) hg.1.1.1 (fun j hj => hl j (by omega))
  have hTN : Tendsto (fun n => sourceC1HolderNorm β δ
      (fun x => (T (f (σ n))).1 x - (T G).1 x)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => Ctr220.sourceC1HolderNorm_nonneg)
      (fun n => hctr (f (σ n)) G)
    simpa only [mul_zero] using hlN.const_mul (1 / 2 : ℝ)
  have hrN := hr.comp hσ.tendsto_atTop
  refine ⟨G, fun x hx => ?_⟩
  have ht := (hTN.add hrN).add hlN
  simp only [add_zero] at ht
  have htri : ∀ n, |(T G).1 x - g x| ≤
      (sourceC1HolderNorm β δ (fun y => (T (f (σ n))).1 y - (T G).1 y) +
        sourceC1HolderNorm β δ (fun y => (T (f (σ n))).1 y - (f (σ n)).1 y)) +
        sourceC1HolderNorm β δ (fun y => (f (σ n)).1 y - g y) := by
    intro n
    have h1 := abs_le_sourceNorm (β := β)
      (((T (f (σ n))).2.1.1.1.sub (T G).2.1.1.1).of_le (by norm_num)) hx
    have h2 := abs_le_sourceNorm (β := β)
      (((T (f (σ n))).2.1.1.1.sub (f (σ n)).2.1.1.1).of_le (by norm_num)) hx
    have h3 := abs_le_sourceNorm (β := β)
      (((f (σ n)).2.1.1.1.sub hg.1.1.1).of_le (by norm_num)) hx
    have hh : |(T G).1 x - g x| ≤
        |(T (f (σ n))).1 x - (T G).1 x| +
          |(T (f (σ n))).1 x - (f (σ n)).1 x| + |(f (σ n)).1 x - g x| := by
      have ha := abs_sub_le ((T G).1 x) ((f (σ n)).1 x) (g x)
      have hb := abs_sub_le ((T G).1 x) ((T (f (σ n))).1 x) ((f (σ n)).1 x)
      rw [abs_sub_comm ((T G).1 x) ((T (f (σ n))).1 x)] at hb
      linarith
    exact hh.trans (add_le_add (add_le_add h1 h2) h3)
  have hz : |(T G).1 x - g x| ≤ 0 := ge_of_tendsto' ht htri
  exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))).symm

end CriticalCollapse.B03265
