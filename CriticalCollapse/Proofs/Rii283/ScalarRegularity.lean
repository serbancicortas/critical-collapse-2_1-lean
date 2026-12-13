module

public import CriticalCollapse.Proofs.Rii295.ScalarApprox

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1360, L.1439–1441): the matching curve depends on the square of `c`. -/
lemma vCurve_abs_parameter (c Λ : ℝ) : vCurve |c| Λ = vCurve c Λ := by
  funext u
  simp only [vCurve, zC, alphaC, sq_abs]

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1279–1281, L.1439–1441): the Region II carrier depends on the square of `c`. -/
lemma regionII_abs_parameter (c Λ uIn : ℝ) : regionII |c| Λ uIn = regionII c Λ uIn := by
  simp only [regionII, zC, alphaC, sq_abs]

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1486–1492): with traces held fixed the integrated approximate field depends
on the square of `c`. This transfers the existing regularity proof to either sign. -/
lemma phiA_abs_parameter (c Λ : ℝ) (θC φC : ℝ → ℝ) :
    CriticalCollapse.phiA |c| Λ θC φC = CriticalCollapse.phiA c Λ θC φC := by
  funext p
  simp only [CriticalCollapse.phiA, CriticalCollapse.thetaA, CriticalCollapse.dvRA,
    CriticalCollapse.gammaA, uCurve, vCurve, zC, alphaC, sq_abs]

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1490–1500): the scalar-definition predecessor's within-domain regularity and
outgoing ODE, for either sign of the canonical scalar parameter. -/
theorem scalarApproxOnCurveC_regularity {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ≠ 0) (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (hΛ : Λ < 0) (huIn : uIn < 0) (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 1 φC (Ico uIn 0)) :
    let R := regionII c Λ uIn
    ContDiffOn ℝ 1 (CriticalCollapse.phiA c Λ θC φC) R ∧
    ∀ p ∈ R, partialV R (CriticalCollapse.phiA c Λ θC φC) p =
      CriticalCollapse.thetaA c Λ θC p * CriticalCollapse.dvRA c Λ p / Real.sqrt (-p.1 / 2) := by
  have hθa : ContDiffOn ℝ 1 θC (Ico (vCurve |c| Λ uIn) 0) := by
    rwa [vCurve_abs_parameter]
  obtain ⟨hsm, hODE⟩ := Rii295.phiA_contDiffOn_and_partialV hn (abs_pos.mpr hc)
    (by simpa only [sq_abs] using hcn) hΛ huIn θC φC hθa hφ
  rw [regionII_abs_parameter, phiA_abs_parameter] at hsm
  refine ⟨hsm, ?_⟩
  intro p hp
  have hpabs : p ∈ regionII |c| Λ uIn := by rwa [regionII_abs_parameter]
  have hd := hODE p hpabs
  change partialV (regionII |c| Λ uIn) (CriticalCollapse.phiA |c| Λ θC φC) p = _ at hd
  rw [regionII_abs_parameter, phiA_abs_parameter] at hd
  simpa only [CriticalCollapse.thetaA, CriticalCollapse.dvRA, CriticalCollapse.gammaA,
    uCurve, vCurve, zC, alphaC, sq_abs] using hd

end CriticalCollapse.Rii283
