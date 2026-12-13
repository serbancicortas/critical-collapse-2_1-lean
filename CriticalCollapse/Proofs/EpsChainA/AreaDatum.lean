module

public import CriticalCollapse.Proofs.EpsChainA.ChartGlue
public import CriticalCollapse.Proofs.Eps290.ConeData

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set
open scoped ContDiff

/-- Graph node P:non-collapsing-data-on-uepsilon-definition
(source L2303–2304): the selected negative vertex has precisely the source
outgoing V-coordinate, and the polynomial inverse returns that vertex. -/
theorem epsilonVertex_inverseChart {n : ℕ} (hn : 1 ≤ n) {eps : ℝ} (heps : 0 < eps) :
    GammaCe.inverseOutgoingChart n (B0.b0VGamma n (Elem.uEps eps)) = Elem.uEps eps := by
  have ha := (NCAsym.uEpsChoice eps heps).1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold GammaCe.inverseOutgoingChart B0.b0VGamma B0.b0Vchart
  rw [neg_neg,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
  have he : (1/(2*(n : ℝ)))*((2*n : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [he,Real.rpow_one,abs_of_neg ha,neg_neg]

/-- Graph node P:non-collapsing-data-on-uepsilon-definition
(source L2303–2328, L2330; VP-15), area-datum component from the ORIGINAL
two source charts. The interior inverse chart, its endpoint and its positive
derivative are proved internally. The global area datum is classical C3,
unique, and realizes the scalar amplitude in both prescribed charts. -/
theorem nonCollapsingDataOnUEpsilonDefinition_areaDatumOfSourceCharts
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
    let L := B0.b0VGamma n (Elem.uEps eps)
    ∃ R PhiEps psi : ℝ → ℝ,
      ContDiffOn ℝ 4 R (Icc L V0) ∧ ContDiffOn ℝ 3 PhiEps (Icc L V0) ∧
      (∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) ∧ R L = 0 ∧
      (∀ V ∈ Ico L 0, R V = r (GammaCe.inverseOutgoingChart n V) ∧
        PhiEps V = (1-eps)*phi (GammaCe.inverseOutgoingChart n V)) ∧
      (∀ V ∈ Icc VC V0, R V = rBar V ∧ PhiEps V = (1-eps)*phiBar V) ∧
      0 < R V0 ∧ ContDiffOn ℝ 3 psi (Icc 0 (R V0)) ∧
      (∀ V ∈ Icc L V0, psi (R V) = PhiEps V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc L V0, other (R V) = PhiEps V) →
        EqOn other psi (Icc 0 (R V0))) := by
  obtain ⟨ha,hchoice⟩ := NCAsym.uEpsChoice eps heps
  refine ⟨ha,hchoice,?_⟩
  intro L
  have hL : L < 0 := B0.b0Vchart_neg ha
  have hInv : GammaCe.inverseOutgoingChart n L = Elem.uEps eps := epsilonVertex_inverseChart hn heps
  have hLVC : L < VC := by
    have hv := (B0.b0Vchart_lt_iff hn ha
      (B0.b0vOfV_neg (n := n) hVC)).mpr
        (by simpa only [← GammaCe.inverseOutgoingChart_eq_b0vOfV] using hstart)
    simpa only [L,B0.b0VGamma,B0.b0Vchart_b0vOfV hn hVC] using hv
  obtain ⟨_,hmap,hJ⟩ := Eps290.inverseOutgoingChart_on_overlap hn hL hInv.ge
  have hchart : ContDiffOn ℝ ∞ (GammaCe.inverseOutgoingChart n) (Ico L 0) := by
    unfold GammaCe.inverseOutgoingChart
    fun_prop
  have hRm : ContDiffOn ℝ 4 (r ∘ GammaCe.inverseOutgoingChart n) (Ico L 0) :=
    (hr.comp hchart hmap).of_le (by simp)
  have hPm : ContDiffOn ℝ 3 (phi ∘ GammaCe.inverseOutgoingChart n) (Ico L 0) :=
    (hphi.comp hchart hmap).of_le (by simp)
  have hRmp : ∀ V ∈ Ico L 0,
      0 < derivWithin (r ∘ GammaCe.inverseOutgoingChart n) (Ico L 0) V := by
    intro V hV
    have hd := ((hr.differentiableOn (by simp) _ (hmap hV)).hasDerivWithinAt.comp V
      (GammaCe.inverseOutgoingChart_hasDerivAt n V).hasDerivWithinAt hmap)
    rw [hd.derivWithin (uniqueDiffOn_Ico L 0 V hV)]
    exact mul_pos (hrv _ (hmap hV)) (GammaCe.outgoingJacobian_pos hn hV.2)
  obtain ⟨hR,hRmEq,hRpEq⟩ := coneCharts_contDiffOn_glue hVC hRm hrBar hrmatch
  obtain ⟨hP,hPmEq,hPpEq⟩ := coneCharts_contDiffOn_glue hVC hPm hphiBar hphimatch
  let R := fun V => if V < 0 then r (GammaCe.inverseOutgoingChart n V) else rBar V
  let P := fun V => if V < 0 then phi (GammaCe.inverseOutgoingChart n V) else phiBar V
  have hRpos := coneCharts_derivWithin_pos hLVC hVC hV0
    (hRm.of_le (by norm_num)) (hrBar.of_le (by norm_num)) hrmatch hRmp hrvBar
  have hR0 : R L = 0 := by
    change (if L < 0 then r (GammaCe.inverseOutgoingChart n L) else rBar L) = 0
    rw [ite_eq_left hL,hInv,hrCenter]
  obtain ⟨hOuter,hPsi,hTrace,hUnique⟩ := Eps290.coneAreaScalar_finiteCone
    (hL.trans hV0) (hR.of_le (by norm_num)) hP hRpos hR0 eps
  refine ⟨R,fun V => (1-eps)*P V,Eps290.coneAreaScalar eps (Icc L V0) R P,
    hR,contDiffOn_const.mul hP,hRpos,hR0,?_,?_,hOuter,hPsi,hTrace,hUnique⟩
  · intro V hV
    exact ⟨hRmEq hV,congrArg (fun x => (1-eps)*x) (hPmEq hV)⟩
  · intro V hV
    exact ⟨hRpEq hV,congrArg (fun x => (1-eps)*x) (hPpEq hV)⟩

end CriticalCollapse.EpsChainA
