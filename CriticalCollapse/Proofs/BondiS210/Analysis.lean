module

public import CriticalCollapse.Proofs.BondiS210.First

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1081–1110): the second v derivative
is C¹ on every off-centre subset with unique derivatives. -/
lemma dv2phi_C1 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D T : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hTD : T ⊆ D) (hTu : UniqueDiffOn ℝ T) (hng : ∀ q ∈ T, q ∉ centerLine)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) :
    ContDiffOn ℝ 1 (partialV D (partialV D φ)) T := by
  obtain ⟨-, -, hAc, hSc, -⟩ := Ode.mgW3v_NC1 h hTD hng
  have hsD : IsDoubleNullSolution k Λ D Ω2 r φ := h.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hsD.2.2.2.2.1.of_le (by exact_mod_cast hsD.1)
  have hQ1 : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hφ2 hsD.2.1
  have hZ0 : ContinuousOn (partialV D (partialV D φ)) D :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hQ1) hsD.2.1).continuousOn
  have hd := fun q (hq : q ∈ T) => Dv3phi159.mgW3vDv3phi h hf (hTD hq) (hng q hq)
  have hdiff : DifferentiableOn ℝ (partialV D (partialV D φ)) T :=
    fun q hq => (hd q hq).1.mono hTD
  have hU : ContDiffOn ℝ (0 : ℕ) (partialU T (partialV D (partialV D φ))) T := by
    refine contDiffOn_zero.2 ?_
    refine ((hAc.continuousOn.mul (hZ0.mono hTD)).add hSc.continuousOn).congr ?_
    intro q hq
    rw [Model2.partialU_subset hTD hTu hq (hd q hq).1, (hd q hq).2.2.1.1]
    rfl
  have hV : ContDiffOn ℝ (0 : ℕ) (partialV T (partialV D (partialV D φ))) T := by
    refine contDiffOn_zero.2 ?_
    have hc : ContinuousOn (partialV D (partialV D (partialV D φ))) T :=
      fun q hq => ((hd q hq).2.1).mono hTD
    refine hc.congr ?_
    intro q hq
    rw [Model2.partialV_subset hTD hTu hq (hd q hq).1]
  simpa using SmallSet2.loc4S_contDiffOn_of_partials hTu hdiff 0 hU hV


end CriticalCollapse.BondiS210
