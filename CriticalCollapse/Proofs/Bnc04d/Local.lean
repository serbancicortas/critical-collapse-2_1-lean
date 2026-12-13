module

public import CriticalCollapse.Proofs.Bnc04d.ActualFixedPoint

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Bnc04b Bnc04c Ode4

/-- Graph node BNC09-04, : all three
actual function-level commuted identities on precisely the punctured source
quadrant. No closed-corner or global smoothness premise is imposed. -/
theorem bnc0904_local_differential {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncPuncturedQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) :
    let D := bncPuncturedQuadrant uEdge η
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    ∀ p ∈ D,
      (2*r p*V (V M) p = -U r p*V (V (V φ)) p - 5*V r p*V M p + thirdSource02 D r φ p) ∧
      (2*r p*U (V M) p = -3*U r p*V M p - 3*V r p*U M p + thirdSource11 D r φ p) ∧
      (2*r p*U (U M) p = -5*U r p*U M p - V r p*U (U (U φ)) p + thirdSource20 D r φ p) :=
  bnc0904_commuted_punctured hη hr hφ hrpos hWave

/-- Graph node BNC09-04, : the
transported mixed jet in the bounded carrier is exactly the source's canonical
T2=U(V(V phi)), including the corner and every one-sided edge point. -/
theorem bnc0904_actualJet_canonical {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    EqOn (transportJets (bncQuadrant uEdge η) φ).1
      (partialU (bncQuadrant uEdge η) (partialV (bncQuadrant uEdge η)
        (partialV (bncQuadrant uEdge η) φ))) (bncQuadrant uEdge η) := by
  obtain ⟨_,_,_,_,hI,hJ⟩ := bnc0904_punctured_patches (uEdge := uEdge) hη
  have hc := bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc hI hJ
  intro p hp
  exact (bnc0904_third_reorder hc.1 hφ hp (hc.2 hp) (1,0) (0,1) (0,1)).symm

end CriticalCollapse.Bnc04d
