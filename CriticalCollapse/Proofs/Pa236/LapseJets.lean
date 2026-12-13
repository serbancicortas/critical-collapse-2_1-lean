module

public import CriticalCollapse.Proofs.Pa236.Exponential
public import CriticalCollapse.Proofs.Pa236.Lapse

@[expose] public section
namespace CriticalCollapse.Pa236
open Set

/-- Graph node P52G-PA (P52-GAPS L63–64): all lapse derivatives needed
in P4 follow from P3 and the exponential chain rule, with one coefficient
chosen before the field, its domain, and the pointwise outgoing scale. -/
theorem p52gPa_lapse_jets (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω2 : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ D → ContDiffOn ℝ k Ω2 D →
      (∀ p ∈ D, 0 < Ω2 p) →
      ∀ (u T x w : ℝ), 0 < T → 0 < x →
      (∀ v ∈ Icc 0 T, (u,v) ∈ D) →
      (∀ v ∈ Icc 0 T, Ω2 (u,v) ≤ (Real.exp 1*C)*x^(w-1)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 → ∀ v ∈ Icc 0 T,
        |((partialV D)^[j] (fun p => Real.log (Ω2 p))) (u,v)| ≤
          (C+1)*x^((j : ℝ)*w)) →
      ∀ j ≤ k-1, ∀ v ∈ Icc 0 T,
        |((partialV D)^[j] Ω2) (u,v)| ≤ A*x^(w-1)*(x^w)^j := by
  obtain ⟨A,hA,hbound⟩ := p52gPa_exponential_jets (k-1) (Real.exp 1*C) (C+1)
    (mul_pos (Real.exp_pos _) (by linarith)) (by linarith)
  refine ⟨A,hA,?_⟩
  intro D Ω2 hD hreg hpos u T x w hT hx htrace hb hd j hj v hv
  let f : ℝ → ℝ := fun t => Real.log (Ω2 (u,t))
  have hlog : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) D :=
    hreg.log (fun p hp => (hpos p hp).ne')
  have hf : ContDiffOn ℝ (k-1 : ℕ) f (Icc 0 T) :=
    (hlog.of_le (by exact_mod_cast Nat.sub_le k 1)).comp
      (contDiffOn_const.prodMk contDiffOn_id) htrace
  have he : EqOn (fun t => Real.exp (f t)) (fun t => Ω2 (u,t)) (Icc 0 T) :=
    fun t ht => Real.exp_log (hpos (u,t) (htrace t ht))
  have hbb : ∀ t ∈ Icc 0 T, Real.exp (f t) ≤ (Real.exp 1*C)*x^(w-1) := by
    intro t ht
    simpa only [f, Real.exp_log (hpos (u,t) (htrace t ht))] using hb t ht
  have hdd : ∀ a : ℕ, 1 ≤ a → a ≤ k-1 → ∀ t ∈ Icc 0 T,
      |iteratedDerivWithin a f (Icc 0 T) t| ≤ (C+1)*(x^w)^a := by
    intro a ha hak t ht
    rw [← Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) hD htrace a
      (hlog.of_le (by norm_cast; omega)) t ht]
    have hh := hd a ha hak t ht
    rw [mul_comm (a : ℝ) w,Real.rpow_mul_natCast hx.le] at hh
    exact hh
  have hh := hbound (Icc 0 T) (uniqueDiffOn_Icc hT) f hf (x^(w-1)) (x^w)
    (by positivity) (by positivity) hbb hdd j hj v hv
  rw [iteratedDerivWithin_congr he hv] at hh
  rw [Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) hD htrace j
    (hreg.of_le (by norm_cast; omega)) v hv]
  exact hh

end CriticalCollapse.Pa236
