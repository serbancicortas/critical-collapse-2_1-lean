module

public import CriticalCollapse.Proofs.Rii283.XiExports
public import CriticalCollapse.Proofs.Rii283.CurveInputs

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set DoubleNull

/-- Graph node RII-XI (arXiv v1 L.1364–1370, L.1561–1572): transport all eight
curve-C data clauses from the Region I restriction to its actual solution extension.
The equalities of partial derivatives are proved using the frozen within-domain
calculus, rather than requiring matching derivatives as new data. -/
lemma hasCurveCData_extension {c Λ uIn A : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hRI : UniqueDiffOn ℝ (regionI c Λ uIn)) (hsub : regionI c Λ uIn ⊆ D)
    (hcurve : curveC c Λ uIn ⊆ regionI c Λ uIn)
    (hdata : HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ) :
    HasCurveCData c Λ uIn D A Ω2 r φ := by
  intro p hp
  have hpRI := hcurve hp
  have hφd := hSol.2.2.2.2.1.differentiableOn (by norm_num) p (hsub hpRI)
  have hrd := hSol.2.2.2.1.differentiableOn (by norm_num) p (hsub hpRI)
  have hφeq := XiOde.partials_restrict hsub (hRI p hpRI) hφd
  have hreq := XiOde.partials_restrict hsub (hRI p hpRI) hrd
  have h := hdata p hp
  simpa only [hφeq.1, hφeq.2, hreq.1, hreq.2] using h

end CriticalCollapse.Rii283.Xi
