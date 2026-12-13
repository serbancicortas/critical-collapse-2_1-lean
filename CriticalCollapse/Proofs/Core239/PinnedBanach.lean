module

public import CriticalCollapse.Proofs.Core239.PinnedBall
public import CriticalCollapse.Proofs.Core239.LowNorm

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology YClass GAb1

/-- Graph node CTX-VC, fixed point: the Banach
iteration on the source trace ball has a fixed point on the closed
interval. Compactness of its C² jets supplies the limit, and the
contraction controls the residual in the source C¹,β norm. -/
theorem pinnedBall_fixedPoint {β η δ K R : ℝ} {F0 : ℝ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) (hR : 0 ≤ R) (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (hne : (pinnedBall β η δ K R F0).Nonempty)
    (T : {F // F ∈ pinnedBall β η δ K R F0} → {F // F ∈ pinnedBall β η δ K R F0})
    (hctr : ∀ F G, sourceC1HolderNorm β δ (fun x => (T F).1 x - (T G).1 x) ≤
      1 / 2 * sourceC1HolderNorm β δ (fun x => F.1 x - G.1 x)) :
    ∃ F : {F // F ∈ pinnedBall β η δ K R F0}, EqOn F.1 (T F).1 (Icc 0 δ) := by
  classical
  obtain ⟨f₀, hf₀⟩ := hne
  let f : ℕ → {F // F ∈ pinnedBall β η δ K R F0} := fun n => (T^[n]) ⟨f₀, hf₀⟩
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
  obtain ⟨σ, g, hσ, hg, hl⟩ := pinnedBall_compact hδ hδ1 hη hηδ hβ hβ1 hK hR (fun n => (f n).2)
  let G : {F // F ∈ pinnedBall β η δ K R F0} := ⟨g, hg⟩
  have hlN := sourceNorm_tendsto hδ hδ1 hβ.le hβ1
    (fun n => (f (σ n)).2.1.1) hg.1.1 hl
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
      (((T (f (σ n))).2.1.1.sub (T G).2.1.1).of_le (by norm_num)) hx
    have h2 := abs_le_sourceNorm (β := β)
      (((T (f (σ n))).2.1.1.sub (f (σ n)).2.1.1).of_le (by norm_num)) hx
    have h3 := abs_le_sourceNorm (β := β)
      (((f (σ n)).2.1.1.sub hg.1.1).of_le (by norm_num)) hx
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

end CriticalCollapse.Core239
