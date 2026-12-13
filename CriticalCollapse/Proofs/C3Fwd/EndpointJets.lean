module

public import CriticalCollapse.Proofs.C3Fwd.LapseNormal

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, zero-height bootstrap endpoint (P52-GAPS L198):
equality of all log-lapse jets at the incoming edge implies equality of
the lapse jets there. The comparison uses the nondegenerate source
vertical interval, so it does not differentiate on the singleton edge. -/
theorem p53gDpre_endpoint_lapse_jets {n : ℕ} {D : Set (ℝ × ℝ)}
    {Ωδ Ωε : ℝ × ℝ → ℝ} {u T : ℝ}
    (hD : UniqueDiffOn ℝ D) (hT : 0 < T)
    (hδ : ContDiffOn ℝ n Ωδ D) (hε : ContDiffOn ℝ n Ωε D)
    (hpδ : ∀ p ∈ D, 0 < Ωδ p) (hpε : ∀ p ∈ D, 0 < Ωε p)
    (htrace : ∀ v ∈ Icc 0 T, (u,v) ∈ D)
    (heLog : ∀ i ≤ n,
      ((partialV D)^[i] (fun p => Real.log (Ωδ p))) (u,0)=
        ((partialV D)^[i] (fun p => Real.log (Ωε p))) (u,0)) :
    ∀ i ≤ n, ((partialV D)^[i] Ωδ) (u,0)=((partialV D)^[i] Ωε) (u,0) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hld := hδ.log (fun p hp => (hpδ p hp).ne')
  have hle := hε.log (fun p hp => (hpε p hp).ne')
  have hJ := uniqueDiffOn_Icc hT
  have hfδ : ContDiffOn ℝ n (fun t => Ωδ (u,t)) (Icc 0 T) :=
    hδ.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hfε : ContDiffOn ℝ n (fun t => Ωε (u,t)) (Icc 0 T) :=
    hε.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hz : Ωδ (u,0)=Ωε (u,0) := by
    have hh := congrArg Real.exp (heLog 0 (Nat.zero_le n))
    simpa only [Function.iterate_zero_apply,Real.exp_log (hpδ _ (htrace 0 h0)),
      Real.exp_log (hpε _ (htrace 0 h0))] using hh
  have hLogJets : ∀ i ≤ n,
      iteratedDerivWithin i (fun t => Real.log (Ωδ (u,t))) (Icc 0 T) 0=
        iteratedDerivWithin i (fun t => Real.log (Ωε (u,t))) (Icc 0 T) 0 := by
    intro i hi
    rw [← Bt233.iterate_partialV_trace hJ hD htrace i (hld.of_le (by exact_mod_cast hi)) 0 h0,
      ← Bt233.iterate_partialV_trace hJ hD htrace i (hle.of_le (by exact_mod_cast hi)) 0 h0]
    exact heLog i hi
  have hJets := Bnc04b.auxiliaryJets_lapseInitial hJ hJ h0 h0 hfδ hfε
    (fun t ht => hpδ (u,t) (htrace t ht)) (fun t ht => hpε (u,t) (htrace t ht)) hz hLogJets
  intro i hi
  rw [Bt233.iterate_partialV_trace hJ hD htrace i (hδ.of_le (by exact_mod_cast hi)) 0 h0,
    Bt233.iterate_partialV_trace hJ hD htrace i (hε.of_le (by exact_mod_cast hi)) 0 h0]
  exact hJets i hi

end CriticalCollapse.C3Fwd
