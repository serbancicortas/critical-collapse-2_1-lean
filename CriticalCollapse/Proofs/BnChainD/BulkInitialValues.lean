module

public import CriticalCollapse.Proofs.BnChainD.BulkActualRows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC09-07: the uniformly
convergent continuous initial jets supplied by BNC09-06 are
equicontinuous on their closed compact interval. Finite early
indices are retained. No derivative of an initial second jet is
required. -/
theorem bnc0907_initial_equicontinuity {a b : ℝ} {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfn : ∀ n, ContinuousOn (fn n) (Icc a b))
    (hl : TendstoUniformlyOn fn f atTop (Icc a b)) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |u-v| < δ → |fn n u-fn n v| ≤ ε := by
  have hf := hl.continuousOn (Frequently.of_forall hfn)
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hl (ε/3) (by positivity))
  let F := fun x (i : Fin (N+1)) => if i.val < N then fn i.val x else f x
  have hF : ContinuousOn F (Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    dsimp only [F]
    split_ifs
    · exact hfn i.val
    · exact hf
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) (ε/3) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro n u hu v hv huv
  have hdist : dist (F u) (F v) < ε/3 := hd u hu v hv (by simpa only [Real.dist_eq] using huv)
  have hcoord (i : Fin (N+1)) : |F u i-F v i| < ε/3 := by
    have hh := norm_le_pi_norm (F u-F v) i
    simpa only [Real.norm_eq_abs,Pi.sub_apply,dist_eq_norm] using hh.trans_lt hdist
  by_cases hn : n < N
  · have he := hcoord ⟨n,by omega⟩
    have hh : |fn n u-fn n v| ≤ ε/3 := by simpa only [F,ite_eq_left hn] using he.le
    linarith
  · have he : |f u-f v| < ε/3 := by
      simpa only [F,Fin.val_last,lt_self_iff_false,ite_false] using hcoord (Fin.last N)
    have hnu := hN n (by omega) u hu
    have hnv := hN n (by omega) v hv
    rw [Real.dist_eq,abs_sub_comm] at hnu hnv
    have ht := abs_sub_le (fn n u) (f u) (fn n v)
    have ht' := abs_sub_le (f u) (f v) (fn n v)
    have hv' : |f v-fn n v|=|fn n v-f v| := abs_sub_comm _ _
    rw [hv'] at ht'
    linarith

/-- Graph node BNC09-07: simultaneous scalar
and log-lapse initial equicontinuity follows from their C0 limits
on the starting curve, with one modulus for both transport rows. -/
theorem bnc0907_initial_pair {a b : ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : ∀ n, ContinuousOn (fn n) (Icc a b))
    (hg : ∀ n, ContinuousOn (gn n) (Icc a b))
    (lf : TendstoUniformlyOn fn f atTop (Icc a b))
    (lg : TendstoUniformlyOn gn g atTop (Icc a b)) :
    ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |u-v| < δ → |fn n u-fn n v| ≤ ε ∧ |gn n u-gn n v| ≤ ε := by
  intro ε hε
  obtain ⟨δ₁,hδ₁,h₁⟩ := bnc0907_initial_equicontinuity hf lf ε hε
  obtain ⟨δ₂,hδ₂,h₂⟩ := bnc0907_initial_equicontinuity hg lg ε hε
  exact ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun n u hu v hv huv =>
    ⟨h₁ n u hu v hv (huv.trans_le (min_le_left _ _)),
     h₂ n u hu v hv (huv.trans_le (min_le_right _ _))⟩⟩

end CriticalCollapse.BnChainD
