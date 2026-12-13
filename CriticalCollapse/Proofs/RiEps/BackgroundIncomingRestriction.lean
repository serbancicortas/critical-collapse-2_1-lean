module

public import CriticalCollapse.Proofs.RiEps.BackgroundScalarMixedRegistered

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2): the scaled background
scalar has the same incoming and mixed jets on the epsilon domain as
on the larger background domain, with the common amplitude factor.
All derivatives use their own closed-domain convention. -/
theorem background_scaledIncomingJets_restrict
    {D Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hsub : Q ⊆ D) (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hf : ContDiffOn ℝ 3 f D) (k : ℝ) :
    let fscaled := fun q => k*f q
    EqOn (partialU Q fscaled) (fun q => k*partialU D f q) Q ∧
    EqOn (partialV Q fscaled) (fun q => k*partialV D f q) Q ∧
    EqOn (partialU Q (partialV Q fscaled)) (fun q => k*partialU D (partialV D f) q) Q ∧
    EqOn (partialU Q (partialU Q fscaled)) (fun q => k*partialU D (partialU D f) q) Q ∧
    EqOn (partialU Q (partialU Q (partialV Q fscaled)))
      (fun q => k*partialU D (partialU D (partialV D f)) q) Q := by
  intro fscaled
  have restrictU {g : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g D) :
      EqOn (partialU Q (fun q => k*g q)) (fun q => k*partialU D g q) Q := by
    intro q hq
    have hd := hg q (hsub hq)
    rw [GT03.partialU_const_mul _ (hQ q hq) (hd.mono hsub),
      Model2.partialU_subset hsub hQ hq hd]
  have eU := restrictU (hf.differentiableOn (by norm_num))
  have eV : EqOn (partialV Q fscaled) (fun q => k*partialV D f q) Q := by
    intro q hq
    have hd := hf.differentiableOn (by norm_num) q (hsub hq)
    dsimp [fscaled]
    rw [GT03.partialV_const_mul _ (hQ q hq) (hd.mono hsub),
      Model2.partialV_subset hsub hQ hq hd]
  have huv := restrictU ((contDiffOn_partialV (n := 2) hf hD).differentiableOn (by norm_num))
  have huu := restrictU ((contDiffOn_partialU (n := 2) hf hD).differentiableOn (by norm_num))
  have eUV : EqOn (partialU Q (partialV Q fscaled)) (fun q => k*partialU D (partialV D f) q) Q :=
    fun q hq => (partialU_congr eV hq).trans (huv hq)
  have eUU : EqOn (partialU Q (partialU Q fscaled)) (fun q => k*partialU D (partialU D f) q) Q :=
    fun q hq => (partialU_congr eU hq).trans (huu hq)
  have huuv := restrictU
    (contDiffOn_partialU (n := 1) (contDiffOn_partialV hf hD) hD).differentiableOn_one
  exact ⟨eU,eV,eUV,eUU,fun q hq => (partialU_congr eUV hq).trans (huuv hq)⟩

end CriticalCollapse.RiEps
