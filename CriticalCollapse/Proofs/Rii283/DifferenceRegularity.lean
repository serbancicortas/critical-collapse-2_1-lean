module

public import CriticalCollapse.Proofs.Rii283.ScalarRegularity

@[expose] public section

namespace CriticalCollapse.Rii283

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1463–1465, L.1488): the source coefficient (∂v r)_a is C¹ on Region II. -/
lemma dvRA_contDiffOn {c Λ uIn : ℝ} : ContDiffOn ℝ 1 (dvRA c Λ) (regionII c Λ uIn) := by
  let R := regionII c Λ uIn
  have hu : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (-p.1) ^ (c ^ 2 + 2)) R :=
    contDiffOn_fst.neg.rpow_const_of_ne (fun p hp => (neg_pos.mpr hp.2.1).ne')
  have hv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (-p.2) ^ (-c ^ 2)) R :=
    contDiffOn_snd.neg.rpow_const_of_ne (fun p hp => (neg_pos.mpr hp.2.2.2).ne')
  have hd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
      1 / 2 + (1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2))) *
        (-p.2) ^ (-c ^ 2) * (-p.1) ^ (c ^ 2 + 2)) R :=
    contDiffOn_const.add ((contDiffOn_const.mul hv).mul hu)
  apply hd.congr
  intro p hp
  simp only [dvRA, abs_of_neg hp.2.1, abs_of_neg hp.2.2.2]

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1486–1492, L.1480–1486): the actual integrated approximate scalar has the
first and outgoing-derivative regularity needed to subtract the wave equations.
The source trace regularity is within its half-open parameter intervals. -/
theorem differenceEquationPsi_approximate_regularity {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ≠ 0) (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (hΛ : Λ < 0) (huIn : uIn < 0) (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφ : ContDiffOn ℝ 1 φC (Ico uIn 0)) :
    let R := regionII c Λ uIn
    let φa := CriticalCollapse.phiA c Λ θC φC
    ContDiffOn ℝ 1 φa R ∧ ContDiffOn ℝ 1 (partialV R φa) R := by
  intro R φa
  obtain ⟨hφa, hdv⟩ := scalarApproxOnCurveC_regularity hn hc hcn hΛ huIn θC φC hθ hφ
  have hθabs : ContDiffOn ℝ 1 θC (Ico (vCurve |c| Λ uIn) 0) := by
    rwa [vCurve_abs_parameter]
  have hθa := (Rii295.thetaA_contDiffOn_and_transport hn (abs_pos.mpr hc)
    (by simpa only [sq_abs] using hcn) hΛ θC hθabs).1
  have heθ : thetaA |c| Λ θC = thetaA c Λ θC := by
    funext p
    simp only [thetaA, gammaA, uCurve, zC, alphaC, sq_abs]
  rw [regionII_abs_parameter, heθ] at hθa
  have hs : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Real.sqrt (-q.1 / 2)) R :=
    (contDiffOn_fst.neg.div_const (2 : ℝ)).sqrt (fun p hp => (by linarith [hp.2.1] : -p.1 / 2 ≠ 0))
  have hs0 : ∀ p ∈ R, Real.sqrt (-p.1 / 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (by linarith [hp.2.1])).ne'
  refine ⟨hφa, ?_⟩
  exact ((hθa.mul dvRA_contDiffOn).div hs hs0).congr (fun p hp => hdv p hp)

end CriticalCollapse.Rii283
