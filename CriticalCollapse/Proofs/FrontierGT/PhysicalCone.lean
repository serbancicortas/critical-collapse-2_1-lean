module

public import CriticalCollapse.Proofs.Prio12.MixedConeRay
public import CriticalCollapse.Proofs.FrontierNC.CharacteristicData
public import CriticalCollapse.Proofs.BnChainA.LandedConeData
public import CriticalCollapse.Proofs.Mono.Monotone

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set Eps290 GammaCe B0 B0x287 Elem EpsChainA Prio12
open scoped ContDiff

/-- Graph node GT-CONT-DM6. The two
source lapse prescriptions give the same physical cone trace on their
overlap and one closed-cone Raychaudhuri constraint through V=0. -/
theorem gtContDm6_physicalCone (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    ∀ eps ∈ Ioo (0 : ℝ) epsCap,
      let a := uEps eps
      let L := b0VGamma n a
      let VC := b0VC n Λ a
      let S := Icc L V0
      uIn < a ∧ a < 0 ∧
      ∃ O OB R P G : ℝ → ℝ,
        (∀ V ∈ S, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        O a = 1 ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        (∀ V ∈ Icc VC V0, G V = OB V) ∧
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
          (interiorLapseCoefficient a eps (fun t => radius (a,b0Vchart n t))
            (fun t => scalar (a,b0Vchart n t)) v) (Ico a 0) v) ∧
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OB t))
          (exteriorLapseCoefficient VC V0 eps (fun t => radius (a,t))
            (fun t => scalar (a,t)) V) (Icc VC V0) V) ∧
        (∀ V ∈ Ico VC 0, OB V =
          2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        ContDiffOn ℝ 4 R S ∧ ContDiffOn ℝ 3 P S ∧ ContDiffOn ℝ 3 G S ∧
        (∀ V ∈ S, 0 < G V) ∧ (∀ V ∈ S, 0 < derivWithin R S V) ∧
        ∀ V ∈ S, derivWithin (fun t => Real.log (G t)) S V * derivWithin R S V =
          derivWithin (derivWithin R S) S V + R V*(derivWithin P S V)^2 := by
  obtain ⟨U,hU,_,H⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  obtain ⟨epsCap,hepsCap,Hcap⟩ := H uIn huIn V0 hV0
  refine ⟨epsCap,hepsCap,?_⟩
  intro κ Ω2 radius scalar hB0SOL hB0EXTPOS eps heps a L VC S
  obtain ⟨haIn,ha,_,_,_,_,hLVC,hVC,hstart,_⟩ := Hcap eps heps
  let r := fun v => radius (a,b0Vchart n v)
  let p := fun v => scalar (a,b0Vchart n v)
  let rBar := fun V => radius (a,V)
  let pBar := fun V => scalar (a,V)
  change L < VC at hLVC
  change VC < 0 at hVC
  change a < inverseOutgoingChart n VC at hstart
  have hn1 : 1 ≤ n := by omega
  have hL : L < 0 := hLVC.trans hVC
  have hInv : inverseOutgoingChart n L = a := epsilonVertex_inverseChart hn1 heps.1
  obtain ⟨hr,hp,hrBar,hpBar,hrv,hrvBar,hrmatch,hpmatch,hrCenter⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
      hB0SOL hB0EXTPOS ⟨haIn.le,ha⟩ hVC hstart
  obtain ⟨_,_,O,OB,R,P,G,_,_,hOp,hOa,hOd,_,_,_,_,hOBd,_,hoverlap,hR,hP,hG,hRv,hGp,_,
      hLtrace,hRtrace,_,_,_,_,_⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_of_sourceTraces hn1 heps.1
      hVC hV0.1 hstart hr hp hrBar hpBar hrv hrvBar hrmatch hpmatch hrCenter
  refine ⟨haIn,ha,O,OB,R,P,G,?_,hOa,fun V hV => (hLtrace V hV).2.2,
    fun V hV => (hRtrace V hV).2.2,hOd,hOBd,hoverlap,hR,hP,hG,hGp,hRv,?_⟩
  · intro V hV
    by_cases hneg : V < 0
    · have h := hLtrace V ⟨hV.1,hneg⟩
      have hChart : b0Vchart n (inverseOutgoingChart n V) = V := by
        rw [inverseOutgoingChart_eq_b0vOfV]
        exact b0Vchart_b0vOfV hn1 hneg
      exact ⟨by simpa only [r,hChart] using h.1, by simpa only [p,hChart] using h.2.1⟩
    · exact ⟨(hRtrace V ⟨hVC.le.trans (le_of_not_gt hneg),hV.2⟩).1,
        (hRtrace V ⟨hVC.le.trans (le_of_not_gt hneg),hV.2⟩).2.1⟩
  · let k := inverseOutgoingChart n
    let J := outgoingJacobian n
    have hGlog : ContDiffOn ℝ 1 (fun V => Real.log (G V)) S :=
      (hG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).log (fun V hV => (hGp V hV).ne')
    have hpc : ContDiffOn ℝ 1 (p ∘ k) (Ico L 0) := by
      obtain ⟨hk,hmap,_⟩ := inverseOutgoingChart_on_overlap hn1 hL hInv.ge
      exact (hp.of_le (by simp)).comp (hk.of_le (by norm_num)) hmap
    have hRayL := gtContDm6_negativeConeRay hn1 hL hInv.ge
      (hr.of_le (by simp)) (hp.of_le (by simp)) hrv hOp hOd
    refine gtContDm6_gluedConeRay hLVC hVC hV0.1.le
      (hR.of_le (by norm_num)) (hP.of_le (by norm_num)) hGlog hRv
      (rL := r ∘ k) (pL := fun V => (1-eps)*(p ∘ k) V)
      (gL := fun V => J V*O (k V))
      (rR := rBar) (pR := fun V => (1-eps)*pBar V) (gR := OB) ?_ hRtrace ?_ ?_
    · intro V hV
      simpa only [k,J,Function.comp_apply,outgoingJacobian_sourceFormula n hV.2] using hLtrace V hV
    · intro V hV
      simpa only [raychaudhuriCoefficient,sub_zero,one_mul,
        derivWithin_const_mul (1-eps) (hpc.differentiableOn (by norm_num) V hV)] using hRayL V hV
    · intro V hV
      have hd : derivWithin (fun v => (1-eps)*pBar v) (Icc VC V0) V =
          (1-eps)*derivWithin pBar (Icc VC V0) V :=
        derivWithin_const_mul (1-eps) (hpBar.differentiableOn (by norm_num) V hV)
      simp only [raychaudhuriCoefficient,sub_zero,one_mul,hd]
      simpa only [exteriorLapseCoefficient] using hOBd V hV

end CriticalCollapse.FrontierGT
