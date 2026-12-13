module

public import CriticalCollapse.Proofs.BnChainA.ActualLoop

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Bnc04b Bnc04d Bnc04e

/-- Graph node BNC09-Rp-LOC#limit-c3, complete scalar upgrade
: the actual loop and forcing convergence
produce continuous third-jet limits on the whole quadrant, including the
corner, and identify them as the third derivatives of the C2 scalar limit.
Operator convergence, forcing convergence and top-jet Cauchy control are
all conclusions of the proof, not additional hypotheses. -/
theorem bnc09RpLoc_actual_scalar_C3 {c η θ θ₀ : ℝ} (hη : 0 < η)
    (hθ : 0 ≤ θ) (hθθ₀ : θ ≤ θ₀) (hθ₀ : θ₀ < 1/2)
    (hsmall : (0.40:ℝ)*((1+θ₀)/(1-θ₀))^4 ≤ 1/2)
    {r φ : ℝ × ℝ → ℝ} {rn φn : ℕ → ℝ × ℝ → ℝ}
    (gr : CornerGeometry c η r ((1-θ)/2) ((1+θ)/2))
    (gn : ∀ n, CornerGeometry c η (rn n) ((1-θ)/2) ((1+θ)/2))
    (hφ : ContDiffOn ℝ 2 φ (bncQuadrant c η))
    (hφn : ∀ n, ContDiffOn ℝ 3 (φn n) (bncQuadrant c η))
    (lr : UniformJetLimit 3 (bncQuadrant c η) rn r)
    (lp : UniformJetLimit 2 (bncQuadrant c η) φn φ)
    (hWave : ∀ n p, p ∈ bncPuncturedQuadrant c η →
      2*rn n p*partialU (bncQuadrant c η) (partialV (bncQuadrant c η) (φn n)) p +
      partialU (bncQuadrant c η) (rn n) p*partialV (bncQuadrant c η) (φn n) p +
      partialV (bncQuadrant c η) (rn n) p*partialU (bncQuadrant c η) (φn n) p = 0)
    (he : ∃ e, Tendsto (fun n => actualBorelEdges hη (hφn n)) atTop (𝓝 e)) :
    ContDiffOn ℝ 3 φ (bncQuadrant c η) ∧ UniformJetLimit 3 (bncQuadrant c η) φn φ := by
  obtain ⟨Z,hZ⟩ := bnc09RpLoc_actual_scalar_loop_limit hη hθ hθθ₀ hθ₀ hsmall gr gn hφ hφn lr lp hWave he
  let Q := bncQuadrant c η
  have hu : UniqueDiffOn ℝ Q := (bnc0904_closed_calculus c hη).1
  have hv : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
  have hint : (interior Q).Nonempty := by
    refine ⟨(c-η/2,c+η/2),?_⟩
    change (c-η/2,c+η/2) ∈ interior (Icc (c-η) c ×ˢ Icc c (c+η))
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hcl : Q ⊆ closure (interior Q) := by
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  have cU {f : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1 : ℕ) f Q) :
      ContDiffOn ℝ k (partialU Q f) Q := Calc.contDiffOn_partialU hu hf
  have cV {f : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1 : ℕ) f Q) :
      ContDiffOn ℝ k (partialV Q f) Q := Calc.contDiffOn_partialV hu hf
  obtain ⟨g0,l0,_,_⟩ := bnc09RpLoc_borel_closed_limit hη
    (fun n => (cU (cU (cU (hφn n)))).continuousOn)
    (fun n p => (congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2)
      (bnc0904_actualBorelJet_canonical hη (hφn n) p)).symm)
    hZ.snd_nhds.snd_nhds
  obtain ⟨g1,l1,_,_⟩ := bnc09RpLoc_borel_closed_limit hη
    (fun n => (cU (cU (cV (hφn n)))).continuousOn)
    (fun n p => (congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1)
      (bnc0904_actualBorelJet_canonical hη (hφn n) p)).symm)
    hZ.snd_nhds.fst_nhds
  obtain ⟨g2,l2,_,_⟩ := bnc09RpLoc_borel_closed_limit hη
    (fun n => (cU (cV (cV (hφn n)))).continuousOn)
    (fun n p => (congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.1)
      (bnc0904_actualBorelJet_canonical hη (hφn n) p)).symm)
    hZ.fst_nhds.fst_nhds
  obtain ⟨g3,l3,_,_⟩ := bnc09RpLoc_borel_closed_limit hη
    (fun n => (cV (cV (cV (hφn n)))).continuousOn)
    (fun n p => (congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1)
      (bnc0904_actualBorelJet_canonical hη (hφn n) p)).symm)
    hZ.fst_nhds.snd_nhds
  exact bnc09RpLoc_scalar_C3_of_third_cauchy hv hu hcl hφn lp
    l0.uniformCauchySeqOn l1.uniformCauchySeqOn l2.uniformCauchySeqOn l3.uniformCauchySeqOn

end CriticalCollapse.BnChainA
