module

public import CriticalCollapse.Proofs.Prio10.WholeBackground
public import CriticalCollapse.Proofs.BdFam.SourceRegularity
public import CriticalCollapse.Proofs.RrChainD.GChartCoefficients
public import CriticalCollapse.Proofs.RiiEps.StripOutgoingRadius

@[expose] public section

namespace CriticalCollapse.Prio10
open Set B0 Elem NCData Rrx294 GammaCe RrChainC RrChainD DoubleNull Gt36 MeasureTheory BdFam

/-- BD-DEC (P65-BONDI-DIFFS L.97–102), the closed-slice calculation
for the eight Bondi families and the two uncommuted fields. -/
theorem bdDec_closed_slices {D E : Set (ℝ × ℝ)} {Λ u eps V Ve : ℝ}
    {O r phi Oe re pe : ℝ × ℝ → ℝ}
    (hD : IsDoubleNullSolution 3 Λ D O r phi)
    (hE : IsDoubleNullSolution 3 Λ E Oe re pe)
    (hDV : ∀ p ∈ D, 0 < partialV D r p)
    (hEV : ∀ p ∈ E, 0 < partialV E re p)
    (hV : V ≤ 0) (hVe : Ve ≤ 0) (he : 0 ≤ eps) (heOne : eps ≤ 1)
    (hBslice : ∀ x ∈ Icc V 0, (u,x) ∈ D)
    (hEslice : ∀ x ∈ Icc Ve 0, (u,x) ∈ E) :
    (∀ q : KFamily,
      |q.value E Oe re pe (u,0) -
        q.scale eps * q.value D O r phi (u,0)| ≤
      |q.value E Oe re pe (u,Ve) -
        q.scale eps * q.value D O r phi (u,V)| +
      (∫ x in Ve..0, |partialV E (q.value E Oe re pe) (u,x)|) +
      ∫ x in V..0, |partialV D (q.value D O r phi) (u,x)|) ∧
    (|bondiGammabar E re (u,0) - bondiGammabar D r (u,0)| ≤
      |bondiGammabar E re (u,Ve) - bondiGammabar D r (u,V)| +
      (∫ x in Ve..0, |partialV E (bondiGammabar E re) (u,x)|) +
      ∫ x in V..0, |partialV D (bondiGammabar D r) (u,x)|) ∧
    (|partialU E pe (u,0) - (1-eps) * partialU D phi (u,0)| ≤
      |partialU E pe (u,Ve) - (1-eps) * partialU D phi (u,V)| +
      (∫ x in Ve..0, |partialV E (partialU E pe) (u,x)|) +
      ∫ x in V..0, |partialV D (partialU D phi) (u,x)|) := by
  have hBare {Q : Set (ℝ × ℝ)} {q : ℝ × ℝ → ℝ}
      (hQ : UniqueDiffOn ℝ Q) (hq : ContDiffOn ℝ 2 q Q) :
      ContDiffOn ℝ 1 (bondiGammabar Q q) Q :=
    contDiffOn_const.mul (Calc.contDiffOn_partialU hQ hq)
  refine ⟨Source.bdDec_kFamily hD hE hDV hEV hVe hV he heOne hBslice hEslice,?_,?_⟩
  · simpa only [one_mul] using BdFam.bdDec_of_inputs hVe hV
      (by norm_num : |(1:ℝ)| ≤ 1)
      (Source.chart_slice_REG hVe hE.2.1 hEslice (hBare hE.2.1 (hE.2.2.2.1.of_le (by norm_num))))
      (Source.chart_slice_REG hV hD.2.1 hBslice (hBare hD.2.1 (hD.2.2.2.1.of_le (by norm_num))))
  · exact BdFam.bdDec_of_inputs hVe hV
      (abs_le.mpr ⟨by linarith,by linarith⟩ : |1-eps| ≤ 1)
      (Source.chart_slice_REG hVe hE.2.1 hEslice
        (Calc.contDiffOn_partialU hE.2.1 (hE.2.2.2.2.1.of_le (by norm_num))))
      (Source.chart_slice_REG hV hD.2.1 hBslice
        (Calc.contDiffOn_partialU hD.2.1 (hD.2.2.2.2.1.of_le (by norm_num))))

/-- BD-DEC (P65-BONDI-DIFFS L.97–102) on a covered physical exterior
strip. The source coordinate is formed from the prescribed cone. Its
outgoing radius Jacobian propagates backwards by the radius wave equation
on the nonnegative-radius part of the actual exterior development. -/
theorem bdDec_of_exterior_coverage (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ, 0 < eps → eps ≤ e → eps < eps1 uIn →
    ∀ V0 ≥ (0 : ℝ),
    ∀ (I : NonCollapsingInteriorData (uEps eps) eps Λ)
      (E : NonCollapsingExteriorData I (epsilonSeam (b0c n) Λ eps)
        (epsilonVSeam n (b0c n) Λ eps) V0),
    let t := uEps eps
    let V := epsilonVSeam n (b0c n) Λ eps
    strip2 uIn t V ⊆ E.domainEps →
    (∀ p ∈ strip2 uIn t V, 0 ≤ E.radiusEps p) →
    ∀ Ob rb pb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n uIn 0) Ob rb pb →
    (∀ p ∈ b0P n uIn 0, 0 < partialV (b0P n uIn 0) rb p) →
    let D := b0P n uIn 0
    let a0 := (b0c n)^2
    let w := tildeV eps a0 |t| (fun x => E.OmegaSq (t,x) / partialV E.domain E.radius (t,x))
    let wE := w V
    let fi := Function.invFunOn w (Icc V 0)
    let Dw := strip2 uIn t wE
    let Ωw := fun p : ℝ × ℝ =>
      E.OmegaEpsSq (p.1,fi p.2) * Real.exp (-coneLogJacobian E a0 (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    ∀ u ∈ Icc uIn t,
      (∀ q : KFamily,
        |q.value Dw Ωw rw φw (u,0) -
          q.scale eps * q.value D Ob rb pb (u,0)| ≤
        |q.value Dw Ωw rw φw (u,wE) -
          q.scale eps * q.value D Ob rb pb (u,V)| +
        (∫ x in wE..0, |partialV Dw (q.value Dw Ωw rw φw) (u,x)|) +
        ∫ x in V..0, |partialV D (q.value D Ob rb pb) (u,x)|) ∧
      (|bondiGammabar Dw rw (u,0) - bondiGammabar D rb (u,0)| ≤
        |bondiGammabar Dw rw (u,wE) - bondiGammabar D rb (u,V)| +
        (∫ x in wE..0, |partialV Dw (bondiGammabar Dw rw) (u,x)|) +
        ∫ x in V..0, |partialV D (bondiGammabar D rb) (u,x)|) ∧
      (|partialU Dw φw (u,0) - (1-eps) * partialU D pb (u,0)| ≤
        |partialU Dw φw (u,wE) - (1-eps) * partialU D pb (u,V)| +
        (∫ x in wE..0, |partialV Dw (partialU Dw φw) (u,x)|) +
        ∫ x in V..0, |partialV D (partialU D pb) (u,x)|) := by
  obtain ⟨U,hU,hU1,e,he,he16,H⟩ := bd_whole_strip_geometry n hn Λ hΛ
  refine ⟨U,hU,hU1,e,he,he16,?_⟩
  intro uIn huIn eps heps heCut he1 V0 hV0 I E t V hcover hr Ob rb pb hD hDV
    D a0 w wE fi Dw Ωw rw φw u hu
  obtain ⟨ht,hV,_,hGeom⟩ := H uIn huIn eps heps heCut he1
  have hsol := (strip2G_actualChartSolution (a := a0) E ht hV hV0 hcover).1
  have hw : IsIncrDiffeoOn 4 w fi (Icc V 0) (Icc wE 0) :=
    strip2G_actualChartC4 E hV hV0
  have hVe : wE < 0 := by
    have h0 : w 0 = 0 := by simp [w,tildeV]
    rw [← h0]
    exact hw.strictMonoOn ⟨le_rfl,hV.le⟩ ⟨hV.le,le_rfl⟩ hV
  have hrw (p : ℝ × ℝ) (hp : p ∈ Dw) : 0 ≤ rw p :=
    hr (p.1,fi p.2) ⟨hp.1,hp.2.1,hw.mapsTo_inv hp.2.2⟩
  have hTerminal (x : ℝ) (hx : x ∈ Icc wE 0) : 0 < partialV Dw rw (t,x) := by
    have hfi : fi x ∈ Icc V 0 := hw.mapsTo_inv hx
    have hTop : (t,fi x) ∈ strip2 uIn t V := ⟨ht.le,le_rfl,hfi⟩
    have hEq :
        partialV Dw rw (t,w (fi x)) =
          Real.exp (-coneLogJacobian E a0 (fi x)) * partialV E.domainEps E.radiusEps (t,fi x) :=
      (strip2G_actualChartCoefficients (a := a0) E ht hV hV0 hcover _ hTop).1
    rw [hw.rightInvOn hx, E.dRadius_eq ⟨hfi.1,hfi.2.trans hV0⟩] at hEq
    rw [hEq]
    exact mul_pos (Real.exp_pos _) (E.dRadius_pos _ ⟨hfi.1,hfi.2.trans hV0⟩)
  have hShape : Dw = RiiEps.strip uIn t wE := by
    ext p
    exact ⟨fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩,fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩⟩
  have hRV : ∀ p ∈ Dw, 0 < partialV Dw rw p := by
    rw [hShape] at hrw hTerminal ⊢
    exact RiiEps.strip_radius_partialV_pos hΛ
      (show IsDoubleNullSolution 3 Λ (RiiEps.strip uIn t wE) Ωw rw φw from hShape ▸ hsol)
      hrw hTerminal
  exact bdDec_closed_slices hD hsol hDV hRV hV.le hVe.le heps.le
    (heCut.trans (he16.trans (by norm_num))) (fun x hx => hGeom ⟨hu,hx⟩)
    (fun x hx => ⟨hu.1,hu.2,hx⟩)

end CriticalCollapse.Prio10
