module

public import CriticalCollapse.Proofs.RrChainC.StripBootstrapEdges

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- STRIP2-CLOSE §§2.2, 2.10: the four
bootstrap functionals are the A1, A2, A3, A4 left-hand sides divided
by their common bootstrap constant and source power weights. Derivatives
are on the ambient solution domain, independently of any test set. -/
noncomputable def stripBootstrapFunctionals (D : Set (ℝ × ℝ))
    (uEnd VEnd Λ a b d1 d2 z M : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
    (gEnd rVEnd : ℝ → ℝ) (i : Fin 4) (p : ℝ × ℝ) : ℝ :=
  let ψ := stripPsi uEnd VEnd φ
  let f := partialU D ψ
  let g := partialV D ψ
  ![((∫ t in VEnd..p.2, g (p.1,t)^2) +
       (∫ s in p.1..uEnd, ∫ t in VEnd..p.2, |s|⁻¹ * g (s,t)^2)) / (M*|p.1|^d1),
    (∫ s in p.1..uEnd, |s|^a*f (s,p.2)^2) / (M*|p.1|^d2),
    |Real.log ((Ω p/partialV D r p)/stripGammaA Λ b uEnd gEnd p)| / (M*|p.1|^z),
    |Real.log (partialV D r p/stripDvRA Λ b uEnd gEnd rVEnd p)| / (M*|p.1|^z)] i

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.2, 2.10): the four
normalized continuation functionals bounded by t are exactly the four
source bootstrap estimates with coefficient t*M. This identifies both
the bootstrap premise t=1 and its improvement t=1/2 on closed edges. -/
theorem strip2B_functionals_iff {D : Set (ℝ × ℝ)}
    {uEnd VEnd Λ a b d1 d2 z M t : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    {gEnd rVEnd : ℝ → ℝ} {p : ℝ × ℝ} (hM : 0 < M) (hp : p.1 < 0) :
    let ψ := stripPsi uEnd VEnd φ
    let f := partialU D ψ
    let g := partialV D ψ
    (∀ i, stripBootstrapFunctionals D uEnd VEnd Λ a b d1 d2 z M Ω r φ gEnd rVEnd i p ≤ t) ↔
      ((∫ v in VEnd..p.2, g (p.1,v)^2) +
        (∫ s in p.1..uEnd, ∫ v in VEnd..p.2, |s|⁻¹ * g (s,v)^2) ≤ (t*M)*|p.1|^d1) ∧
      ((∫ s in p.1..uEnd, |s|^a*f (s,p.2)^2) ≤ (t*M)*|p.1|^d2) ∧
      |Real.log ((Ω p/partialV D r p)/stripGammaA Λ b uEnd gEnd p)| ≤ (t*M)*|p.1|^z ∧
      |Real.log (partialV D r p/stripDvRA Λ b uEnd gEnd rVEnd p)| ≤ (t*M)*|p.1|^z := by
  intro ψ f g
  have hU : 0 < |p.1| := abs_pos.mpr hp.ne
  have H (X d : ℝ) : X/(M*|p.1|^d) ≤ t ↔ X ≤ (t*M)*|p.1|^d := by
    rw [div_le_iff₀ (show 0 < M*|p.1|^d by positivity),mul_assoc]
  constructor
  · intro h
    exact ⟨(H _ d1).mp (h 0),(H _ d2).mp (h 1),(H _ z).mp (h 2),(H _ z).mp (h 3)⟩
  · rintro ⟨h1,h2,h3,h4⟩ i
    fin_cases i
    · exact (H _ d1).mpr h1
    · exact (H _ d2).mpr h2
    · exact (H _ z).mpr h3
    · exact (H _ z).mpr h4

end CriticalCollapse.RrChainC
