module

public import CriticalCollapse.Proofs.EpsChainA.Lapse
public import CriticalCollapse.Proofs.EpsChainA.BackgroundTraces
public import CriticalCollapse.Proofs.EpsChainA.CanonicalCone
public import CriticalCollapse.Proofs.EpsChainA.MassCoverage
public import CriticalCollapse.Proofs.B0ChainB.SourceExports

@[expose] public section
namespace CriticalCollapse.FrontierNC
open Set B0 B0x287 Elem EpsChainA
open scoped ContDiff

/-- Graph node P:non-collapsing-data-on-uepsilon-definition (arXiv v1 L.2362–2390).
The two positive lapses on the characteristic cone satisfy their prescribed
within-interval equations and agree under the source chart change. The
common characteristic data determine the area scalar and the initial
traces of every maximal future development in the sense of VP-15. -/
theorem nonCollapsingDataOnUEpsilonDefinition
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ Vstar > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
      ∃ epsCap > 0, ∀ (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hBackground :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u, b0VGamma n u) = 0 ∧
        scalar (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (_hExterior : ∀ p ∈ regionExt uIn V0,
      kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) radius p ∧
      0 < kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2)),
      ∀ eps ∈ Ioo (0 : ℝ) epsCap,
      let a := Elem.uEps eps
      let VC := b0VC n Λ a
      let r : ℝ → ℝ := fun v => radius (a,b0Vchart n v)
      let phi : ℝ → ℝ := fun v => scalar (a,b0Vchart n v)
      let rBar : ℝ → ℝ := fun V => radius (a,V)
      let phiBar : ℝ → ℝ := fun V => scalar (a,V)
    Elem.uEps eps < 0 ∧ |Elem.uEps eps|^(-2*eps) = 4 ∧
    let a := Elem.uEps eps
    let L := B0.b0VGamma n a
    ∃ O OB R PhiEps G psi : ℝ → ℝ,
      ContDiffOn ℝ ∞ r (Ico a 0) ∧
      ContDiffOn ℝ ∞ (fun v => (1-eps)*phi v) (Ico a 0) ∧
      ContDiffOn ℝ ∞ O (Ico a 0) ∧
      (∀ v ∈ Ico a 0, 0 < O v) ∧ O a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log ((O t)^2))
        (Eps290.interiorLapseCoefficient a eps r phi v) (Ico a 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log ((other t)^2))
          (Eps290.interiorLapseCoefficient a eps r phi v) (Ico a 0) v) →
        EqOn other O (Ico a 0)) ∧
      ContDiffOn ℝ 3 OB (Icc VC V0) ∧
      (∀ V ∈ Icc VC V0, 0 < OB V) ∧
      (OB VC)^2 = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*
        (O (GammaCe.inverseOutgoingChart n VC))^2 ∧
      (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log ((OB t)^2))
        (Eps290.exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V0, 0 < other V) →
        (other VC)^2 = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*
          (O (GammaCe.inverseOutgoingChart n VC))^2 →
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log ((other t)^2))
          (Eps290.exteriorLapseCoefficient VC V0 eps rBar phiBar V) (Icc VC V0) V) →
        EqOn other OB (Icc VC V0)) ∧
      (∀ V ∈ Ico VC 0, (OB V)^2 = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*
        (O (GammaCe.inverseOutgoingChart n V))^2) ∧
      ContDiffOn ℝ 4 R (Icc L V0) ∧ ContDiffOn ℝ 3 PhiEps (Icc L V0) ∧
      ContDiffOn ℝ 3 G (Icc L V0) ∧
      (∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) ∧
      (∀ V ∈ Icc L V0, 0 < G V) ∧ R L = 0 ∧
      (∀ V ∈ Ico L 0, R V = r (GammaCe.inverseOutgoingChart n V) ∧
        PhiEps V = (1-eps)*phi (GammaCe.inverseOutgoingChart n V) ∧
        G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*(O (GammaCe.inverseOutgoingChart n V))^2) ∧
      (∀ v ∈ Ico a 0, R (b0Vchart n v) = r v ∧
        PhiEps (b0Vchart n v) = (1-eps)*phi v) ∧
      (∀ V ∈ Icc VC V0, R V = rBar V ∧ PhiEps V = (1-eps)*phiBar V ∧ G V = (OB V)^2) ∧
      0 < R V0 ∧ ContDiffOn ℝ 3 psi (Icc 0 (R V0)) ∧
      (∀ V ∈ Icc L V0, psi (R V) = PhiEps V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc L V0, other (R V) = PhiEps V) →
        EqOn other psi (Icc 0 (R V0))) ∧
      (∀ (D : Set (ℝ × ℝ)) (OD RD PD : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (R V0) psi D OD RD PD →
        IsDevelopment 2 Λ (R V0) psi D OD RD PD ∧
        ∀ V ∈ Icc L V0, (0,2*R V) ∈ D ∧
          RD (0,2*R V) = R V ∧ PD (0,2*R V) = PhiEps V) := by
  obtain ⟨U,hU,_hU1,H⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  obtain ⟨UB,VB,hUB,hVB,_⟩ := B0ChainB.b0Extpos_source n hn Λ hΛ
  refine ⟨min U UB,lt_min hU hUB,min 1 VB,lt_min zero_lt_one hVB,?_⟩
  intro uIn huIn V0 hV0
  have hu : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U UB)).trans_lt huIn.1,huIn.2⟩
  have hV : V0 ∈ Ioc 0 1 := ⟨hV0.1,hV0.2.trans (min_le_left 1 VB)⟩
  obtain ⟨epsCap,hepsCap,Hcap⟩ := H uIn hu V0 hV
  refine ⟨epsCap,hepsCap,?_⟩
  intro Ω2 radius scalar hB0SOL hB0EXTPOS eps heps a VC r phi rBar phiBar
  have hg := Hcap eps heps
  have ha : a ∈ Ico uIn 0 := ⟨hg.1.le,hg.2.1⟩
  have hVC : VC < 0 := hg.2.2.2.2.2.2.2.1
  have hstart : a < GammaCe.inverseOutgoingChart n VC := hg.2.2.2.2.2.2.2.2.1
  obtain ⟨hr,hphi,hrBar,hphiBar,hrv,hrvBar,hrmatch,hphimatch,hrCenter⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
      hB0SOL hB0EXTPOS ha hVC hstart
  have hn1 : 1 ≤ n := by omega
  have ha0 : a < 0 := ha.2
  refine ⟨ha0,hg.2.2.2.1,?_⟩
  let L := b0VGamma n a
  obtain ⟨O,hO,hOp,hOa,hOd,hOu⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_lapseOdeInterior ha0 eps hr hphi hrv
  have hCmem : VC ∈ Ico VC 0 := ⟨le_rfl,hVC⟩
  have hCchart := (Eps290.inverseOutgoingChart_on_overlap hn1 hVC hstart.le).2.1 hCmem
  obtain ⟨OB,hOB,hOBp,hOBa,hOBd,hOBu⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_lapseOdeExterior hn1 hVC hV0.1
      (hOp _ hCchart) eps hrBar hphiBar hrvBar
  have hover := nonCollapsingDataOnUEpsilonDefinition_overlapConsistency hn1 hVC hV0.1.le
    hstart.le (hr.of_le (by simp)) (hphi.of_le (by simp))
    (hrBar.of_le (by norm_num)) (hphiBar.of_le (by norm_num)) hrmatch hphimatch hrv
    (fun v hv => sq_pos_of_pos (hOp v hv)) (fun V hV => sq_pos_of_pos (hOBp V hV))
    hOd hOBd (by rwa [GammaCe.outgoingJacobian_sourceFormula n hVC])
  have hInv : GammaCe.inverseOutgoingChart n L = a := epsilonVertex_inverseChart hn1 heps.1
  have hL : L < 0 := B0.b0Vchart_neg ha0
  have hLVC : L < VC := by
    have hv := (B0.b0Vchart_lt_iff hn1 ha0 (B0.b0vOfV_neg (n := n) hVC)).mpr
      (by simpa only [← GammaCe.inverseOutgoingChart_eq_b0vOfV] using hstart)
    simpa only [L,B0.b0VGamma,B0.b0Vchart_b0vOfV hn1 hVC] using hv
  have hmap := (Eps290.inverseOutgoingChart_on_overlap hn1 hL hInv.ge).2.1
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
      (fun V => GammaCe.outgoingJacobian n V*(O (GammaCe.inverseOutgoingChart n V))^2)
      (Ico L 0) := (hJ.mul ((hO.comp hk hmap).pow 2)).of_le (by simp)
  have hRmp : ∀ V ∈ Ico L 0,
      0 < derivWithin (r ∘ GammaCe.inverseOutgoingChart n) (Ico L 0) V := by
    intro V hV
    have hd := (hr.differentiableOn (by simp) _ (hmap hV)).hasDerivWithinAt.comp V
      (GammaCe.inverseOutgoingChart_hasDerivAt n V).hasDerivWithinAt hmap
    rw [hd.derivWithin (uniqueDiffOn_Ico L 0 V hV)]
    exact mul_pos (hrv _ (hmap hV)) (GammaCe.outgoingJacobian_pos hn1 hV.2)
  obtain ⟨R,P,G,psi,hR,hP,hG,hRp,hGp,hR0,hMinus,hPlus,hOuter,hPsi,hTrace,hUnique⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_glueAreaData hLVC hVC hV0.1
      hRm hPm hOm hrBar hphiBar (hOB.pow 2) hrmatch hphimatch
      (fun V hV => by
        rw [GammaCe.outgoingJacobian_sourceFormula n hV.2]
        exact hover V hV)
      hRmp hrvBar
      (fun V hV => mul_pos (GammaCe.outgoingJacobian_pos hn1 hV.2) (sq_pos_of_pos (hOp _ (hmap hV))))
      (fun V hV => sq_pos_of_pos (hOBp V hV)) (by simpa only [Function.comp_apply,hInv] using hrCenter)
  refine ⟨O,OB,R,P,G,psi,hr,contDiffOn_const.mul hphi,hO,hOp,hOa,hOd,hOu,hOB,hOBp,hOBa,hOBd,hOBu,
    hover,hR,hP,hG,hRp,hGp,hR0,?_,?_,hPlus,hOuter,hPsi,hTrace,hUnique,?_⟩
  · intro V hV
    have hh := hMinus V hV
    rw [GammaCe.outgoingJacobian_sourceFormula n hV.2] at hh
    exact hh
  · intro v hv
    have hV : b0Vchart n v ∈ Ico L 0 :=
      ⟨(b0Vchart_le_iff hn1 ha0 hv.2).2 hv.1,b0Vchart_neg hv.2⟩
    have hh := hMinus _ hV
    simp only [Function.comp_apply,sourceChart_inverse hn1 hv.2] at hh
    exact ⟨hh.1,hh.2.1⟩
  · intro D OD RD PD hMax
    refine ⟨hMax.1,?_⟩
    have hm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hR.continuousOn hRp
    intro V hV
    have hLo := hm.monotoneOn (left_mem_Icc.mpr ((hLVC.trans hVC).trans hV0.1).le) hV hV.1
    have hHi := hm.monotoneOn hV (right_mem_Icc.mpr ((hLVC.trans hVC).trans hV0.1).le) hV.2
    rw [hR0] at hLo
    have hp : (0,2*R V) ∈ initialCone (R V0) :=
      ⟨rfl,by dsimp only; linarith,by dsimp only; linarith⟩
    have hd := hMax.1.2.2.2.2.2.2.2.2 (0,2*R V) hp
    have hd' : RD (0,2*R V) = R V ∧ PD (0,2*R V) = psi (R V) := by
      simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hd
    exact ⟨hMax.1.2.2.2.2.1 hp,hd'.1,hd'.2.trans (hTrace V hV)⟩

end CriticalCollapse.FrontierNC
