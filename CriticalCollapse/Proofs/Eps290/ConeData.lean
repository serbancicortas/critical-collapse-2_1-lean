module

public import CriticalCollapse.Proofs.Eps290.RaychaudhuriChange
public import CriticalCollapse.Proofs.NcAsym.Core

@[expose] public section
namespace CriticalCollapse.Eps290
open Set
open scoped ContDiff

/-- Graph node P:non-collapsing-data-on-uepsilon-definition
(source L2303–2328): construction of the characteristic radius, scalar and
positive squared lapse in both source charts, including their exact overlap.
The conclusion is stated as the source clauses, not as an estimate bundle.
Here a is the prescribed vertex; its explicit epsilon choice is supplied below. -/
theorem nonCollapsingDataOnUEpsilonDefinition_characteristicData
    {n : ℕ} (hn : 1 ≤ n) {a VC V0 : ℝ} (ha : a < 0) (hVC : VC < 0) (hV0 : 0 < V0)
    (hstart : a ≤ GammaCe.inverseOutgoingChart n VC) (eps : ℝ)
    (r phi rBar phiBar : ℝ → ℝ)
    (hr : ContDiffOn ℝ ∞ r (Ico a 0)) (hphi : ContDiffOn ℝ ∞ phi (Ico a 0))
    (hrBar : ContDiffOn ℝ 4 rBar (Icc VC V0)) (hphiBar : ContDiffOn ℝ 3 phiBar (Icc VC V0))
    (hrv : ∀ v ∈ Ico a 0, 0 < derivWithin r (Ico a 0) v)
    (hrvBar : ∀ V ∈ Icc VC V0, 0 < derivWithin rBar (Icc VC V0) V)
    (hrmatch : ∀ V ∈ Ico VC 0, rBar V = r (GammaCe.inverseOutgoingChart n V))
    (hphimatch : ∀ V ∈ Ico VC 0, phiBar V = phi (GammaCe.inverseOutgoingChart n V)) :
    ∃ rEps phiEps OmegaEpsSq rBarEps phiBarEps OmegaBarEpsSq : ℝ → ℝ,
      rEps = r ∧ phiEps = (fun v => (1 - eps) * phi v) ∧
      ContDiffOn ℝ ∞ rEps (Ico a 0) ∧ ContDiffOn ℝ ∞ phiEps (Ico a 0) ∧
      ContDiffOn ℝ ∞ OmegaEpsSq (Ico a 0) ∧
      (∀ v ∈ Ico a 0, 0 < OmegaEpsSq v) ∧ OmegaEpsSq a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (OmegaEpsSq t))
        ((derivWithin (derivWithin rEps (Ico a 0)) (Ico a 0) v +
          rEps v * (derivWithin phiEps (Ico a 0) v)^2) / derivWithin rEps (Ico a 0) v)
            (Ico a 0) v) ∧
      rBarEps = rBar ∧ phiBarEps = (fun V => (1 - eps) * phiBar V) ∧
      ContDiffOn ℝ 4 rBarEps (Icc VC V0) ∧ ContDiffOn ℝ 3 phiBarEps (Icc VC V0) ∧
      ContDiffOn ℝ 3 OmegaBarEpsSq (Icc VC V0) ∧
      (∀ V ∈ Icc VC V0, 0 < OmegaBarEpsSq V) ∧
      OmegaBarEpsSq VC = 2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ) *
        OmegaEpsSq (GammaCe.inverseOutgoingChart n VC) ∧
      (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OmegaBarEpsSq t))
        ((derivWithin (derivWithin rBarEps (Icc VC V0)) (Icc VC V0) V +
          rBarEps V * (derivWithin phiBarEps (Icc VC V0) V)^2) / derivWithin rBarEps (Icc VC V0) V)
            (Icc VC V0) V) ∧
      (∀ V ∈ Ico VC 0, rBarEps V = rEps (GammaCe.inverseOutgoingChart n V) ∧
        phiBarEps V = phiEps (GammaCe.inverseOutgoingChart n V) ∧
        OmegaBarEpsSq V = 2 * (n : ℝ) * |V|^((2*n-1 : ℕ) : ℝ) *
          OmegaEpsSq (GammaCe.inverseOutgoingChart n V)) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (other t))
          (interiorLapseCoefficient a eps r phi v) (Ico a 0) v) → EqOn other OmegaEpsSq (Ico a 0)) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V0, 0 < other V) →
        other VC = 2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ) * OmegaEpsSq (GammaCe.inverseOutgoingChart n VC) →
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (other t))
          (exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V) →
            EqOn other OmegaBarEpsSq (Icc VC V0)) := by
  obtain ⟨O, hOreg, hOpos, hOa, hODE, hOuniq⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_lapseOdeInterior ha eps hr hphi hrv
  have hmap := (inverseOutgoingChart_on_overlap hn hVC hstart).2.1
  let M := GammaCe.outgoingJacobian n VC * O (GammaCe.inverseOutgoingChart n VC)
  have hM : 0 < M := mul_pos (GammaCe.outgoingJacobian_pos hn hVC)
    (hOpos _ (hmap ⟨le_rfl, hVC⟩))
  obtain ⟨OB, hOBreg, hOBpos, hOBa, hBODE, hOBuniq⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_lapseOdeExterior (hVC.trans hV0) hM eps hrBar hphiBar hrvBar
  have hOover := nonCollapsingDataOnUEpsilonDefinition_overlapConsistency hn hVC hV0.le hstart
    (hr.of_le (by simp)) (hphi.of_le (by simp))
    (hrBar.of_le (by norm_num)) (hphiBar.of_le (by norm_num)) hrmatch hphimatch hrv
    hOpos hOBpos hODE hBODE hOBa
  have hphiD : ∀ v ∈ Ico a 0,
      derivWithin (fun t => (1 - eps) * phi t) (Ico a 0) v =
        (1 - eps) * derivWithin phi (Ico a 0) v := by
    intro v hv
    exact ((hphi.differentiableOn (by simp) v hv).hasDerivWithinAt.const_mul _).derivWithin
      (uniqueDiffOn_Ico a 0 v hv)
  have hphiBD : ∀ V ∈ Icc VC V0,
      derivWithin (fun t => (1 - eps) * phiBar t) (Icc VC V0) V =
        (1 - eps) * derivWithin phiBar (Icc VC V0) V := by
    intro V hV
    exact ((hphiBar.differentiableOn (by norm_num) V hV).hasDerivWithinAt.const_mul _).derivWithin
      (uniqueDiffOn_Icc (hVC.trans hV0) V hV)
  refine ⟨r, fun v => (1 - eps) * phi v, O, rBar, fun V => (1 - eps) * phiBar V, OB,
    rfl, rfl, hr, contDiffOn_const.mul hphi, hOreg, hOpos, hOa, ?_, rfl, rfl,
    hrBar, contDiffOn_const.mul hphiBar, hOBreg, hOBpos, ?_, ?_, ⟨?_, hOuniq, ?_⟩⟩
  · intro v hv
    simpa only [hphiD v hv] using hODE v hv
  · rw [hOBa]
    dsimp [M]
    rw [GammaCe.outgoingJacobian_sourceFormula n hVC]
  · intro V hV
    simpa only [hphiBD V hV] using hBODE V hV
  · intro V hV
    exact ⟨hrmatch V hV, congrArg (fun t => (1 - eps) * t) (hphimatch V hV), hOover V hV⟩
  · intro other hp hb hd
    apply hOBuniq other hp _ hd
    simpa only [M, GammaCe.outgoingJacobian_sourceFormula n hVC] using hb

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (source L2304):
the explicit negative vertex exists and satisfies exactly the defining equation. -/
theorem nonCollapsingDataOnUEpsilonDefinition_vertex (eps : ℝ) (heps : 0 < eps) :
    ∃ a : ℝ, a < 0 ∧ |a| ^ (-2 * eps) = 4 :=
  ⟨Elem.uEps eps, NCAsym.uEpsChoice eps heps⟩

/-- Graph node P:non-collapsing-data-on-uepsilon-definition
(source L2303–2328): the explicit epsilon vertex and both complete
characteristic-data prescriptions, including uniqueness and overlap.
The subsequent choice of any maximal development is represented by the
frozen IsMaximalDevelopment predicate; no existence of one is asserted. -/
theorem nonCollapsingDataOnUEpsilonDefinition
    {n : ℕ} (hn : 1 ≤ n) (eps : ℝ) (heps : 0 < eps)
    {VC V0 : ℝ} (hVC : VC < 0) (hV0 : 0 < V0)
    (hstart : Elem.uEps eps ≤ GammaCe.inverseOutgoingChart n VC)
    (r phi rBar phiBar : ℝ → ℝ)
    (hr : ContDiffOn ℝ ∞ r (Ico (Elem.uEps eps) 0)) (hphi : ContDiffOn ℝ ∞ phi (Ico (Elem.uEps eps) 0))
    (hrBar : ContDiffOn ℝ 4 rBar (Icc VC V0)) (hphiBar : ContDiffOn ℝ 3 phiBar (Icc VC V0))
    (hrv : ∀ v ∈ Ico (Elem.uEps eps) 0, 0 < derivWithin r (Ico (Elem.uEps eps) 0) v)
    (hrvBar : ∀ V ∈ Icc VC V0, 0 < derivWithin rBar (Icc VC V0) V)
    (hrmatch : ∀ V ∈ Ico VC 0, rBar V = r (GammaCe.inverseOutgoingChart n V))
    (hphimatch : ∀ V ∈ Ico VC 0, phiBar V = phi (GammaCe.inverseOutgoingChart n V)) :
    Elem.uEps eps < 0 ∧ |Elem.uEps eps|^(-2 * eps) = 4 ∧
    ∃ rEps phiEps OmegaEpsSq rBarEps phiBarEps OmegaBarEpsSq : ℝ → ℝ,
      rEps = r ∧ phiEps = (fun v => (1 - eps) * phi v) ∧
      ContDiffOn ℝ ∞ rEps (Ico (Elem.uEps eps) 0) ∧ ContDiffOn ℝ ∞ phiEps (Ico (Elem.uEps eps) 0) ∧
      ContDiffOn ℝ ∞ OmegaEpsSq (Ico (Elem.uEps eps) 0) ∧
      (∀ v ∈ Ico (Elem.uEps eps) 0, 0 < OmegaEpsSq v) ∧ OmegaEpsSq (Elem.uEps eps) = 1 ∧
      (∀ v ∈ Ico (Elem.uEps eps) 0, HasDerivWithinAt (fun t => Real.log (OmegaEpsSq t))
        ((derivWithin (derivWithin rEps (Ico (Elem.uEps eps) 0)) (Ico (Elem.uEps eps) 0) v +
          rEps v * (derivWithin phiEps (Ico (Elem.uEps eps) 0) v)^2) / derivWithin rEps (Ico (Elem.uEps eps) 0) v)
            (Ico (Elem.uEps eps) 0) v) ∧
      rBarEps = rBar ∧ phiBarEps = (fun V => (1 - eps) * phiBar V) ∧
      ContDiffOn ℝ 4 rBarEps (Icc VC V0) ∧ ContDiffOn ℝ 3 phiBarEps (Icc VC V0) ∧
      ContDiffOn ℝ 3 OmegaBarEpsSq (Icc VC V0) ∧
      (∀ V ∈ Icc VC V0, 0 < OmegaBarEpsSq V) ∧
      OmegaBarEpsSq VC = 2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ) *
        OmegaEpsSq (GammaCe.inverseOutgoingChart n VC) ∧
      (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OmegaBarEpsSq t))
        ((derivWithin (derivWithin rBarEps (Icc VC V0)) (Icc VC V0) V +
          rBarEps V * (derivWithin phiBarEps (Icc VC V0) V)^2) / derivWithin rBarEps (Icc VC V0) V)
            (Icc VC V0) V) ∧
      (∀ V ∈ Ico VC 0, rBarEps V = rEps (GammaCe.inverseOutgoingChart n V) ∧
        phiBarEps V = phiEps (GammaCe.inverseOutgoingChart n V) ∧
        OmegaBarEpsSq V = 2 * (n : ℝ) * |V|^((2*n-1 : ℕ) : ℝ) *
          OmegaEpsSq (GammaCe.inverseOutgoingChart n V)) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico (Elem.uEps eps) 0, 0 < other v) → other (Elem.uEps eps) = 1 →
        (∀ v ∈ Ico (Elem.uEps eps) 0, HasDerivWithinAt (fun t => Real.log (other t))
          (interiorLapseCoefficient (Elem.uEps eps) eps r phi v) (Ico (Elem.uEps eps) 0) v) → EqOn other OmegaEpsSq (Ico (Elem.uEps eps) 0)) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V0, 0 < other V) →
        other VC = 2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ) * OmegaEpsSq (GammaCe.inverseOutgoingChart n VC) →
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (other t))
          (exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V) →
            EqOn other OmegaBarEpsSq (Icc VC V0)) := by
  obtain ⟨ha, hchoice⟩ := NCAsym.uEpsChoice eps heps
  exact ⟨ha, hchoice, nonCollapsingDataOnUEpsilonDefinition_characteristicData hn ha hVC hV0
    hstart eps r phi rBar phiBar hr hphi hrBar hphiBar hrv hrvBar hrmatch hphimatch⟩

end CriticalCollapse.Eps290
