module

public import CriticalCollapse.Proofs.Dv3phi159.Main

@[expose] public section

namespace CriticalCollapse.Mgw281

open Set Filter Topology

/-- Graph node MG-W3V, clauses (i)–(ii) (MASS-GAP L1043–1047,
L1061–1104): the mixed derivative is C¹ off the centre, the third outgoing
derivative exists and is continuous there, and it obeys (T3). The derivative
in (T3) is along the incoming slice, including its one-sided endpoints. -/
theorem mgW3vDoubleNull {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) :
    ContDiffOn ℝ 1 (partialU D (partialV D φ)) (D \ centerLine) ∧
    (∀ p ∈ D \ centerLine,
      DifferentiableWithinAt ℝ (partialU D (partialV D φ)) D p) ∧
    ContinuousOn (partialV D (partialU D (partialV D φ))) (D \ centerLine) ∧
    (∀ p ∈ D \ centerLine,
      DifferentiableWithinAt ℝ (partialV D (partialV D φ)) D p) ∧
    ContinuousOn (partialV D (partialV D (partialV D φ))) (D \ centerLine) ∧
    (∀ p ∈ D \ centerLine,
      HasDerivWithinAt (fun s => partialV D (partialV D (partialV D φ)) (s, p.2))
        (Ode.mgW3vA D r p * partialV D (partialV D (partialV D φ)) p +
          partialV D (Ode.mgW3vA D r) p * partialV D (partialV D φ) p +
          partialV D (Ode.mgW3vS D r φ) p)
        {s | (s, p.2) ∈ D} p.1) := by
  obtain ⟨hN, hNc, hAc, hSc, hNv⟩ :=
    Ode.mgW3v_NC1 h (K := D \ centerLine) sdiff_subset (fun _ hp => hp.2)
  have hNreg : ContDiffOn ℝ 1 (partialU D (partialV D φ)) (D \ centerLine) :=
    hNc.congr hN
  have hs := h.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hQ1 := DoubleNull.contDiffOn_partialV (n := 1) hφ2 hs.2.1
  have hZc : ContinuousOn (partialV D (partialV D φ)) D :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hQ1) hs.2.1).continuousOn
  have hd := fun p (hp : p ∈ D \ centerLine) =>
    Dv3phi159.mgW3vDv3phi h hf hp.1 hp.2
  refine ⟨hNreg, ?_, ?_, fun p hp => (hd p hp).1,
    fun p hp => ((hd p hp).2.1).mono sdiff_subset, fun p hp => (hd p hp).2.2.2⟩
  · intro p hp
    apply (hNreg.differentiableOn (by norm_num) p hp).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin]
    exact ⟨centerLineᶜ, (isClosed_eq continuous_fst continuous_snd).isOpen_compl,
      hp.2, fun q hq => ⟨hq.2, hq.1⟩⟩
  · exact ((hAc.continuousOn.mul (hZc.mono sdiff_subset)).add hSc.continuousOn).congr hNv

end CriticalCollapse.Mgw281
