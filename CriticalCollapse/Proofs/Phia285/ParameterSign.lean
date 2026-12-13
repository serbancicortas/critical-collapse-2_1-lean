module

public import CriticalCollapse.Proofs.Rii295.ScalarApprox

@[expose] public section
namespace CriticalCollapse.Phia285

open Set

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1360–1362, L.1375, L.1409, L.1429, L.1433), helper:
for fixed traces every approximation coefficient depends on c only through c². -/
theorem approximation_square_parameter {c d Λ uIn : ℝ} (hcd : c ^ 2 = d ^ 2)
    (θC φC : ℝ → ℝ) :
    vCurve c Λ = vCurve d Λ ∧ regionII c Λ uIn = regionII d Λ uIn ∧
    phiA c Λ θC φC = phiA d Λ θC φC ∧
    thetaA c Λ θC = thetaA d Λ θC ∧ dvRA c Λ = dvRA d Λ := by
  have hα : alphaC c = alphaC d := by simp only [alphaC, hcd]
  have hz : zC c = zC d := by simp only [zC, hcd]
  have hv : vCurve c Λ = vCurve d Λ := by funext u; simp only [vCurve, hcd, hα, hz]
  have hu : uCurve c Λ = uCurve d Λ := by funext v; simp only [uCurve, hcd, hα, hz]
  have hγ : gammaA c Λ = gammaA d Λ := by funext p; simp only [gammaA, hcd, hα, hu]
  have hθ : thetaA c Λ θC = thetaA d Λ θC := by funext p; simp only [thetaA, hu, hγ]
  have hr : dvRA c Λ = dvRA d Λ := by funext p; simp only [dvRA, hcd]
  refine ⟨hv, ?_, ?_, hθ, hr⟩
  · simp only [regionII, hcd, hα, hz]
  · funext p
    simp only [phiA, hv, hθ, hr]

/-- Graph node `P:dv-phi-a-leading-asymptotic#dv-phi-a-asymptotic`
(arXiv v1 L.1490–1492), helper: the landed scalar-definition derivative formula
holds for either nonzero sign of c, by its dependence on c². -/
theorem phiA_partialV_eitherSign {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ} (hc : c ≠ 0)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (huIn : uIn < 0)
    (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 1 φC (Ico uIn 0)) :
    ∀ p ∈ regionII c Λ uIn,
      partialV (regionII c Λ uIn) (phiA c Λ θC φC) p =
        thetaA c Λ θC p * dvRA c Λ p / Real.sqrt (-p.1 / 2) := by
  obtain ⟨hv, hR, hφa, hθa, hra⟩ :=
    approximation_square_parameter (c := |c|) (d := c) (Λ := Λ) (uIn := uIn) (sq_abs c) θC φC
  have hθ' : ContDiffOn ℝ 1 θC (Ico (vCurve |c| Λ uIn) 0) := by rwa [hv]
  have hc' : 0 < |c| := abs_pos.mpr hc
  have hcn' : |c| ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := (sq_abs c).trans hcn
  have H := (Rii295.phiA_contDiffOn_and_partialV hn hc' hcn' hΛ huIn θC φC hθ' hφ).2
  intro p hp
  have hp' : p ∈ regionII |c| Λ uIn := by rwa [hR]
  have hh := H p hp'
  change partialV (regionII |c| Λ uIn) (phiA |c| Λ θC φC) p =
    thetaA |c| Λ θC p * dvRA |c| Λ p / Real.sqrt (-p.1 / 2) at hh
  rwa [hR, hφa, hθa, hra] at hh

end CriticalCollapse.Phia285
