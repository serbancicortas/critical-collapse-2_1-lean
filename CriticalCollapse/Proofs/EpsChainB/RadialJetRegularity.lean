module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set BdBondi

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
qualitative Bondi component E4 (RIIE1-CLOSE section 3): radial
differentiation costs one source derivative at every finite order.
All derivatives keep the original physical domain, including its seam.
No regularity of a higher derivative of the corrected chart is assumed. -/
theorem physicalRadialJets_contDiffOn {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hv : ∀ q ∈ D, partialV D r q ≠ 0) (m j : ℕ)
    (hr : ContDiffOn ℝ (m+j+1 : ℕ) r D)
    (hf : ContDiffOn ℝ (m+j : ℕ) f D) :
    ContDiffOn ℝ m ((radial D r)^[j] f) D := by
  induction j generalizing m f with
  | zero => simpa only [Function.iterate_zero, id_eq, Nat.add_zero] using hf
  | succ j ih =>
    have hf' : ContDiffOn ℝ (m+j+1 : ℕ) f D := by
      simpa only [Nat.add_assoc] using hf
    have hr' : ContDiffOn ℝ (m+j+1 : ℕ) r D :=
      hr.of_le (by exact_mod_cast (show m+j+1 ≤ m+(j+1)+1 by omega))
    have hd : ContDiffOn ℝ (m+j : ℕ) (radial D r f) D :=
      (Calc.contDiffOn_partialV hD hf').div (Calc.contDiffOn_partialV hD hr') hv
    rw [Function.iterate_succ_apply]
    exact ih m hr' hd

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
physical qualitative E4 (RIIE1-CLOSE E1/E4): a classical C3
solution with positive outgoing radius derivative has all scalar Bondi
jets through order three continuous on its entire physical domain.
The result includes the seam whenever the primitive solution does. -/
theorem solution_scalarRadialJets_continuous {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hv : ∀ q ∈ D, 0 < partialV D r q) :
    ∀ j : ℕ, j ≤ 3 → ContinuousOn ((radial D r)^[j] φ) D := by
  intro j hj
  have hr : ContDiffOn ℝ (0+j+1 : ℕ) r D :=
    hs.2.2.2.1.of_le (by exact_mod_cast (show 0+j+1 ≤ 3+1 by omega))
  have hf : ContDiffOn ℝ (0+j : ℕ) φ D :=
    hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+j ≤ 3 by omega))
  exact (physicalRadialJets_contDiffOn hs.2.1 (fun q hq => (hv q hq).ne') 0 j hr hf).continuousOn

end CriticalCollapse.EpsChainB
