module

public import CriticalCollapse.Proofs.Bt233.Edges
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P5IMP-A1 (on-Q calculus): the all-order normal Leibniz
formula needs only a nondegenerate vertical trace in the actual domain.
This includes the outgoing edge of a zero-width bootstrap rectangle. -/
theorem normal_product_on_vertical_trace {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {f g : ℝ × ℝ → ℝ} {n : ℕ} {u V : ℝ}
    (hD : UniqueDiffOn ℝ D) (hJ : UniqueDiffOn ℝ J)
    (htrace : ∀ v ∈ J, (u,v) ∈ D) (hV : V ∈ J)
    (hf : ContDiffOn ℝ n f D) (hg : ContDiffOn ℝ n g D) :
    ((partialV D)^[n] (fun p => f p*g p)) (u,V) =
      Bnc04b.auxiliaryJetProduct n (fun j => ((partialV D)^[j] f) (u,V))
        (fun j => ((partialV D)^[j] g) (u,V)) := by
  have hfs : ContDiffOn ℝ n (fun v => f (u,v)) J :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hgs : ContDiffOn ℝ n (fun v => g (u,v)) J :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  rw [Bt233.iterate_partialV_trace hJ hD htrace n (hf.mul hg) V hV]
  change iteratedDerivWithin n ((fun v => f (u,v))*(fun v => g (u,v))) J V = _
  rw [iteratedDerivWithin_mul hV hJ (hfs V hV) (hgs V hV)]
  unfold Bnc04b.auxiliaryJetProduct
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  dsimp only
  rw [Bt233.iterate_partialV_trace hJ hD htrace j (hf.of_le (by exact_mod_cast hjn)) V hV,
    Bt233.iterate_partialV_trace hJ hD htrace (n-j)
      (hg.of_le (by exact_mod_cast Nat.sub_le n j)) V hV]

end CriticalCollapse.ExtOwnerA
