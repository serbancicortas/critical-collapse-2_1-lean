module

public import CriticalCollapse.Proofs.Rii283.UniversalScalar
public import CriticalCollapse.Proofs.Eiib299.Main

@[expose] public section

namespace CriticalCollapse.Rii283.Universal

open Set

/-- Graph node P:energy-estimates-ii-proposition#boundary-term-dV-psi-on-C
(arXiv v1 L.1571–1578): the source boundary pointwise and integral bounds,
with the scalar-approximation predecessor discharged by the universal caller-fields export.
The positive source data constant A precedes U and C(n,|Λ|,A). -/
theorem boundaryTermDVPsiOnC_of_curveData
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
          let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let dV := partialV D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          (∀ V' ∈ Set.Icc (VC p.1) p.2,
            |dV (uC V', V')| ≤ C * |V'| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1))) ∧
          (∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2) ≤
            C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
  exact Eiib299.boundaryTermDVPsiOnC_of_curveData_of_inputs n hn Λ hΛ A hA
    (scalarApproxOnCurveC n hn Λ hΛ A hA)

/-- Graph node P:energy-estimates-ii-proposition#boundary-term-dV-psi-on-C
(arXiv v1 L.1571–1578): the source boundary pointwise and integral bounds,
with the scalar-approximation predecessor discharged by the universal caller-fields export.
All constants depend only on n,|Λ|, before c, uIn and arbitrary source fields. -/
theorem boundaryTermDVPsiOnC
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
          let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let dV := partialV D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCenterData RI (phiCenterLog c) Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          |dV (uC p.2, p.2)| ≤ C * |p.2| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) ∧
          (∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2) ≤
            C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
  exact Eiib299.boundaryTermDVPsiOnC_of_inputs n hn Λ hΛ
    (scalarApproxOnCurveC n hn Λ hΛ)

/-- Graph node P:energy-estimates-ii-proposition#boundary-term-du-psi-on-C
(arXiv v1 L.1581–1587): the source boundary pointwise and integral bounds,
with the scalar-approximation predecessor discharged by the universal caller-fields export.
The positive source data constant A precedes U and C(n,|Λ|,A). -/
theorem boundaryTermDuPsiOnC_of_curveData
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
          let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let dU := partialU D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          (∀ u' ∈ Set.Icc p.1 (uC p.2), |dU (u', VC u')| ≤ C * |u'| ^ (1 - alphaC c)) ∧
          (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) ≤
            C * |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) ∧
          3 + c ^ 2 - 2 * alphaC c = (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  exact Eiib299.boundaryTermDuPsiOnC_of_curveData_of_inputs n hn Λ hΛ A hA
    (scalarApproxOnCurveC n hn Λ hΛ A hA)

/-- Graph node P:energy-estimates-ii-proposition#boundary-term-du-psi-on-C
(arXiv v1 L.1581–1587): the source boundary pointwise and integral bounds,
with the scalar-approximation predecessor discharged by the universal caller-fields export.
All constants depend only on n,|Λ|, before c, uIn and arbitrary source fields. -/
theorem boundaryTermDuPsiOnC
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
          let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let dU := partialU D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCenterData RI (phiCenterLog c) Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          (∀ u' ∈ Set.Icc p.1 (uC p.2), |dU (u', VC u')| ≤ C * |u'| ^ (1 - alphaC c)) ∧
          (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) ≤
            C * |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) ∧
          3 + c ^ 2 - 2 * alphaC c = (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  exact Eiib299.boundaryTermDuPsiOnC_of_inputs n hn Λ hΛ
    (scalarApproxOnCurveC n hn Λ hΛ)

end CriticalCollapse.Rii283.Universal
