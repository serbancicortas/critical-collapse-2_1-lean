module

public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set B0 B0x287 Elem GammaCe

/-- STRIP2-G/J, Definition 6.1 on the negative outgoing cone. The
prescribed unchanged radius inherits the B0-MONO lower bound in the
original coordinate. This supplies the seam radius sign even if the
first-strip solution and the background have different domains. -/
theorem strip2G_firstStripSlope_fromBackground {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 t seam : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hu : uIn ≤ t) (ht : t < seam) (hs : seam < 0) (hV0 : 0 < V0)
    (hBG : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    {Q : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ}
    (hCone : ∀ v ∈ Icc t seam, (t,v) ∈ Q)
    (hR : DifferentiableOn ℝ R Q)
    (hTrace : ∀ v ∈ Icc t seam, R (t,v) = r (t,b0Vchart n v)) :
    ∀ v ∈ Icc t seam, 1/2 ≤ partialV Q R (t,v) := by
  have hConeBG (v : ℝ) (hv : v ∈ Icc t seam) : (t,v) ∈ b0D uIn :=
    ⟨hu,hv.1,hv.2.trans_lt hs⟩
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ (hu.trans_lt (ht.trans hs)) hV0 hBG
  intro v hv
  have hEq := partialV_eq_of_scaled_cone_data ht hConeBG hCone
    ((hBG.2.1 1).2.1.differentiableOn (by norm_num)) hR
    (c := 1) (fun w hw => by simpa only [one_mul,toUV] using hTrace w hw) hv
  rw [one_mul] at hEq
  rw [hEq]
  exact (hMono _ (hConeBG v hv)).2.1

end CriticalCollapse.RrChainD
