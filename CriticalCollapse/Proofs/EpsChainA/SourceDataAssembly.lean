module

public import CriticalCollapse.Proofs.EpsChainA.AreaDatum
public import CriticalCollapse.Proofs.EpsChainA.DataGlue

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set
open scoped ContDiff

/-- Graph node P:non-collapsing-data-on-uepsilon-definition
(source L2303–2330, VP-15), assembly on the original source traces.
The two complete lapse prescriptions and uniqueness, the common C3 metric,
the unique C3 area datum and its realization in ANY maximal development
hold together for the same witnesses. Background trace realization remains
a source application; maximal-development existence is not asserted. -/
theorem nonCollapsingDataOnUEpsilonDefinition_of_sourceTraces
    {n : ℕ} (hn : 1 ≤ n) {eps VC V0 : ℝ} (heps : 0 < eps)
    (hVC : VC < 0) (hV0 : 0 < V0)
    (hstart : Elem.uEps eps < GammaCe.inverseOutgoingChart n VC)
    {r phi rBar phiBar : ℝ → ℝ}
    (hr : ContDiffOn ℝ ∞ r (Ico (Elem.uEps eps) 0))
    (hphi : ContDiffOn ℝ ∞ phi (Ico (Elem.uEps eps) 0))
    (hrBar : ContDiffOn ℝ 4 rBar (Icc VC V0))
    (hphiBar : ContDiffOn ℝ 3 phiBar (Icc VC V0))
    (hrv : ∀ v ∈ Ico (Elem.uEps eps) 0, 0 < derivWithin r (Ico (Elem.uEps eps) 0) v)
    (hrvBar : ∀ V ∈ Icc VC V0, 0 < derivWithin rBar (Icc VC V0) V)
    (hrmatch : ∀ V ∈ Ico VC 0, rBar V = r (GammaCe.inverseOutgoingChart n V))
    (hphimatch : ∀ V ∈ Ico VC 0, phiBar V = phi (GammaCe.inverseOutgoingChart n V))
    (hrCenter : r (Elem.uEps eps) = 0) :
    Elem.uEps eps < 0 ∧ |Elem.uEps eps|^(-2*eps) = 4 ∧
    let a := Elem.uEps eps
    let L := B0.b0VGamma n a
    ∃ O OB R PhiEps G psi : ℝ → ℝ,
      ContDiffOn ℝ ∞ O (Ico a 0) ∧
      (∀ v ∈ Ico a 0, 0 < O v) ∧ O a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
        (Eps290.interiorLapseCoefficient a eps r phi v) (Ico a 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (other t))
          (Eps290.interiorLapseCoefficient a eps r phi v) (Ico a 0) v) →
        EqOn other O (Ico a 0)) ∧
      ContDiffOn ℝ 3 OB (Icc VC V0) ∧
      (∀ V ∈ Icc VC V0, 0 < OB V) ∧
      OB VC = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n VC) ∧
      (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OB t))
        (Eps290.exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V0, 0 < other V) →
        other VC = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n VC) →
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (other t))
          (Eps290.exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V) →
        EqOn other OB (Icc VC V0)) ∧
      (∀ V ∈ Ico VC 0, OB V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*
        O (GammaCe.inverseOutgoingChart n V)) ∧
      ContDiffOn ℝ 4 R (Icc L V0) ∧ ContDiffOn ℝ 3 PhiEps (Icc L V0) ∧
      ContDiffOn ℝ 3 G (Icc L V0) ∧
      (∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) ∧
      (∀ V ∈ Icc L V0, 0 < G V) ∧ R L = 0 ∧
      (∀ V ∈ Ico L 0, R V = r (GammaCe.inverseOutgoingChart n V) ∧
        PhiEps V = (1-eps)*phi (GammaCe.inverseOutgoingChart n V) ∧
        G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
      (∀ V ∈ Icc VC V0, R V = rBar V ∧ PhiEps V = (1-eps)*phiBar V ∧ G V = OB V) ∧
      0 < R V0 ∧ ContDiffOn ℝ 3 psi (Icc 0 (R V0)) ∧
      (∀ V ∈ Icc L V0, psi (R V) = PhiEps V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc L V0, other (R V) = PhiEps V) →
        EqOn other psi (Icc 0 (R V0))) ∧
      (∀ (Lambda : ℝ) (D : Set (ℝ × ℝ)) (OD RD PD : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Lambda (R V0) psi D OD RD PD →
        IsDevelopment 2 Lambda (R V0) psi D OD RD PD ∧
        ∀ V ∈ Icc L V0, (0,2*R V) ∈ D ∧
          RD (0,2*R V) = R V ∧ PD (0,2*R V) = PhiEps V) := by
  obtain ⟨ha,hchoice⟩ := NCAsym.uEpsChoice eps heps
  refine ⟨ha,hchoice,?_⟩
  intro a L
  obtain ⟨rE,pE,O,rBE,pBE,OB,hrE,hpE,_,_,hO,hOp,hOa,hOd,hrBE,hpBE,_,_,hOB,hOBp,hOBa,hOBd,
    hover,hOu,hOBu⟩ := Eps290.nonCollapsingDataOnUEpsilonDefinition_characteristicData
      hn ha hVC hV0 hstart.le eps r phi rBar phiBar hr hphi hrBar hphiBar hrv hrvBar
      hrmatch hphimatch
  subst rE
  subst pE
  subst rBE
  subst pBE
  have hInv : GammaCe.inverseOutgoingChart n L = a := epsilonVertex_inverseChart hn heps
  have hL : L < 0 := B0.b0Vchart_neg ha
  have hLVC : L < VC := by
    have hv := (B0.b0Vchart_lt_iff hn ha (B0.b0vOfV_neg (n := n) hVC)).mpr
      (by simpa only [← GammaCe.inverseOutgoingChart_eq_b0vOfV] using hstart)
    simpa only [L,B0.b0VGamma,B0.b0Vchart_b0vOfV hn hVC] using hv
  have hmap := (Eps290.inverseOutgoingChart_on_overlap hn hL hInv.ge).2.1
  have hk : ContDiffOn ℝ ∞ (GammaCe.inverseOutgoingChart n) (Ico L 0) := by
    unfold GammaCe.inverseOutgoingChart
    fun_prop
  have hJ : ContDiffOn ℝ ∞ (GammaCe.outgoingJacobian n) (Ico L 0) := by
    unfold GammaCe.outgoingJacobian
    fun_prop
  have hRm : ContDiffOn ℝ 4 (r ∘ GammaCe.inverseOutgoingChart n) (Ico L 0) :=
    (hr.comp hk hmap).of_le (by simp)
  have hPm : ContDiffOn ℝ 3 (phi ∘ GammaCe.inverseOutgoingChart n) (Ico L 0) :=
    (hphi.comp hk hmap).of_le (by simp)
  have hOm : ContDiffOn ℝ 3
      (fun V => GammaCe.outgoingJacobian n V*O (GammaCe.inverseOutgoingChart n V))
      (Ico L 0) := (hJ.mul (hO.comp hk hmap)).of_le (by simp)
  have hRmp : ∀ V ∈ Ico L 0,
      0 < derivWithin (r ∘ GammaCe.inverseOutgoingChart n) (Ico L 0) V := by
    intro V hV
    have hd := (hr.differentiableOn (by simp) _ (hmap hV)).hasDerivWithinAt.comp V
      (GammaCe.inverseOutgoingChart_hasDerivAt n V).hasDerivWithinAt hmap
    rw [hd.derivWithin (uniqueDiffOn_Ico L 0 V hV)]
    exact mul_pos (hrv _ (hmap hV)) (GammaCe.outgoingJacobian_pos hn hV.2)
  obtain ⟨R,P,G,psi,hR,hP,hG,hRp,hGp,hR0,hMinus,hPlus,hOuter,hPsi,hTrace,hUnique⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_glueAreaData hLVC hVC hV0
      hRm hPm hOm hrBar hphiBar hOB hrmatch hphimatch
      (fun V hV => by
        rw [GammaCe.outgoingJacobian_sourceFormula n hV.2]
        exact (hover V hV).2.2)
      hRmp hrvBar
      (fun V hV => mul_pos (GammaCe.outgoingJacobian_pos hn hV.2) (hOp _ (hmap hV)))
      hOBp (by simpa only [Function.comp_apply,hInv] using hrCenter)
  refine ⟨O,OB,R,P,G,psi,hO,hOp,hOa,?_,hOu,hOB,hOBp,hOBa,?_,hOBu,
    fun V hV => (hover V hV).2.2,hR,hP,hG,hRp,hGp,hR0,?_,hPlus,
    hOuter,hPsi,hTrace,hUnique,?_⟩
  · intro v hv
    simpa only [Eps290.interiorLapseCoefficient, Eps290.raychaudhuriCoefficient,
      derivWithin_const_mul (1-eps) (hphi.differentiableOn (by simp) v hv)] using hOd v hv
  · intro V hV
    simpa only [Eps290.exteriorLapseCoefficient, Eps290.raychaudhuriCoefficient,
      derivWithin_const_mul (1-eps) (hphiBar.differentiableOn (by norm_num) V hV)] using hOBd V hV
  · intro V hV
    have hh := hMinus V hV
    rw [GammaCe.outgoingJacobian_sourceFormula n hV.2] at hh
    exact hh
  · intro Lambda D OD RD PD hMax
    refine ⟨hMax.1,?_⟩
    have hm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hR.continuousOn hRp
    intro V hV
    have hLo := hm.monotoneOn (left_mem_Icc.mpr ((hLVC.trans hVC).trans hV0).le) hV hV.1
    have hHi := hm.monotoneOn hV (right_mem_Icc.mpr ((hLVC.trans hVC).trans hV0).le) hV.2
    rw [hR0] at hLo
    have hp : (0,2*R V) ∈ initialCone (R V0) :=
      ⟨rfl,by dsimp only; linarith,by dsimp only; linarith⟩
    have hd := hMax.1.2.2.2.2.2.2.2.2 (0,2*R V) hp
    have hd' : RD (0,2*R V) = R V ∧ PD (0,2*R V) = psi (R V) := by
      simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hd
    exact ⟨hMax.1.2.2.2.2.1 hp,hd'.1,hd'.2.trans (hTrace V hV)⟩

end CriticalCollapse.EpsChainA
