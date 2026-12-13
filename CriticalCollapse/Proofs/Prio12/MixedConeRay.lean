module

public import CriticalCollapse.Proofs.EpsChainA.BackgroundData

@[expose] public section

namespace CriticalCollapse.Prio12

open Set Eps290 GammaCe B0 B0x287 Elem EpsChainA
open scoped ContDiff

/-- The source Ray-v equation in the original negative coordinate gives
the logarithmic lapse derivative in the paper's power chart, up to the
closed vertex. The physical zero edge is handled by the other chart. -/
theorem gtContDm6_negativeConeRay {n : ℕ} (hn : 1 ≤ n) {a L eps : ℝ}
    (hL : L < 0) (hstart : a ≤ inverseOutgoingChart n L)
    {r phi O : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ico a 0)) (hphi : ContDiffOn ℝ 1 phi (Ico a 0))
    (hrv : ∀ v ∈ Ico a 0, 0 < derivWithin r (Ico a 0) v)
    (hO : ∀ v ∈ Ico a 0, 0 < O v)
    (hRay : ∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
      (raychaudhuriCoefficient (Ico a 0) eps r phi v) (Ico a 0) v) :
    let k := inverseOutgoingChart n
    let J := outgoingJacobian n
    ∀ V ∈ Ico L 0, HasDerivWithinAt (fun W => Real.log (J W*O (k W)))
      (raychaudhuriCoefficient (Ico L 0) eps (r ∘ k) (phi ∘ k) V) (Ico L 0) V := by
  intro k J V hV
  obtain ⟨hk,hmap,hJ⟩ := inverseOutgoingChart_on_overlap hn hL hstart
  have hU := uniqueDiffOn_Ico L 0
  have hEq : EqOn (derivWithin k (Ico L 0)) J (Ico L 0) := fun W hW => (hJ W hW).1
  have hJp (W : ℝ) (hW : W ∈ Ico L 0) : 0 < J W := (hEq hW) ▸ (hJ W hW).2
  have hj : ContDiffOn ℝ 1 J (Ico L 0) :=
    (hk.derivWithin hU (by norm_num)).congr (fun W hW => (hEq hW).symm)
  have hdJ := ((hj.differentiableOn (by norm_num) V hV).hasDerivWithinAt.log (hJp V hV).ne')
  have hdO := (hRay (k V) (hmap hV)).comp V
    (hk.differentiableOn (by norm_num) V hV).hasDerivWithinAt hmap
  have hlog (W : ℝ) (hW : W ∈ Ico L 0) :
      Real.log (J W*O (k W)) = Real.log (J W)+Real.log (O (k W)) :=
    Real.log_mul (hJp W hW).ne' (hO _ (hmap hW)).ne'
  have hd := (hdJ.add hdO).congr (fun W hW => hlog W hW) (hlog V hV)
  have hc := raychaudhuriCoefficient_change hU (uniqueDiffOn_Ico a 0) eps hr hphi
    hk hmap (fun W hW => (hrv _ (hmap hW)).ne') (fun W hW => (hJ W hW).2.ne') V hV
  rw [derivWithin_congr hEq (hEq hV)] at hc
  change raychaudhuriCoefficient (Ico L 0) eps (r ∘ k) (phi ∘ k) V =
    derivWithin J (Ico L 0) V/derivWithin k (Ico L 0) V + derivWithin k (Ico L 0) V *
      raychaudhuriCoefficient (Ico a 0) eps r phi (k V) at hc
  have hquot : derivWithin J (Ico L 0) V/derivWithin k (Ico L 0) V =
      derivWithin J (Ico L 0) V/J V := by rw [hEq hV]
  rw [hc,hquot,mul_comm (derivWithin k (Ico L 0) V)]
  exact hd

/-- The two source Raychaudhuri equations give the constraint on the
whole glued outgoing cone required by the mixed data application.
The within-cone radius derivative is used even at the matching endpoint. -/
theorem gtContDm6_gluedConeRay {L VC V0 : ℝ}
    (hLVC : L < VC) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {R P G rL pL gL rR pR gR : ℝ → ℝ}
    (hR : ContDiffOn ℝ 2 R (Icc L V0))
    (hP : ContDiffOn ℝ 1 P (Icc L V0))
    (hG : ContDiffOn ℝ 1 (fun v => Real.log (G v)) (Icc L V0))
    (hRv : ∀ v ∈ Icc L V0, 0 < derivWithin R (Icc L V0) v)
    (hleft : ∀ v ∈ Ico L 0, R v = rL v ∧ P v = pL v ∧ G v = gL v)
    (hright : ∀ v ∈ Icc VC V0, R v = rR v ∧ P v = pR v ∧ G v = gR v)
    (hRayL : ∀ v ∈ Ico L 0, HasDerivWithinAt (fun t => Real.log (gL t))
      (raychaudhuriCoefficient (Ico L 0) 0 rL pL v) (Ico L 0) v)
    (hRayR : ∀ v ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (gR t))
      (raychaudhuriCoefficient (Icc VC V0) 0 rR pR v) (Icc VC V0) v) :
    ∀ v ∈ Icc L V0, derivWithin (fun t => Real.log (G t)) (Icc L V0) v *
        derivWithin R (Icc L V0) v =
      derivWithin (derivWithin R (Icc L V0)) (Icc L V0) v +
        R v*(derivWithin P (Icc L V0) v)^2 := by
  let T := Icc L V0
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Icc ((hLVC.trans hVC).trans_le hV0)
  have transfer {S : Set ℝ} (hS : UniqueDiffOn ℝ S) (hST : S ⊆ T)
      {r p g : ℝ → ℝ}
      (he : ∀ v ∈ S, R v = r v ∧ P v = p v ∧ G v = g v)
      (hd : ∀ v ∈ S, HasDerivWithinAt (fun t => Real.log (g t))
        (raychaudhuriCoefficient S 0 r p v) S v) :
      ∀ v ∈ S, derivWithin (fun t => Real.log (G t)) T v =
        raychaudhuriCoefficient T 0 R P v := by
    intro v hv
    have hrestrict := raychaudhuriCoefficient_restrict hST hS hT 0 hR hP hv
    have hcongr := raychaudhuriCoefficient_congr 0
      (fun x hx => (he x hx).1) (fun x hx => (he x hx).2.1) hv
    have hlog (x : ℝ) (hx : x ∈ S) : Real.log (G x) = Real.log (g x) :=
      congrArg Real.log (he x hx).2.2
    have hd' := ((hd v hv).congr hlog (hlog v hv)).derivWithin (hS v hv)
    rw [derivWithin_subset hST (hS v hv)
      (hG.differentiableOn (by norm_num) v (hST hv))] at hd'
    exact hd'.trans (hcongr.symm.trans hrestrict)
  intro v hv
  have hq : derivWithin (fun t => Real.log (G t)) T v =
      raychaudhuriCoefficient T 0 R P v := by
    by_cases hneg : v < 0
    · exact transfer (uniqueDiffOn_Ico L 0) (fun _ hx => ⟨hx.1,hx.2.le.trans hV0⟩)
        hleft hRayL v ⟨hv.1,hneg⟩
    · exact transfer (uniqueDiffOn_Icc (hVC.trans_le hV0))
        (Icc_subset_Icc_left hLVC.le) hright hRayR v ⟨hVC.le.trans (le_of_not_gt hneg),hv.2⟩
  have hprod := (eq_div_iff (hRv v hv).ne').mp hq
  simpa only [raychaudhuriCoefficient,sub_zero,one_mul] using hprod


/-- The Definition 6.1 cone witnesses from the full background have all
the trace and Raychaudhuri properties used in the mixed development.
The radius and scalar on the two source pieces are identified with the
same background traces in the physical power chart. -/
theorem gtContDm6_sourceConeRay (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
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
      let S := Icc L V0
      uIn < a ∧ a < 0 ∧
      ∃ O R P G : ℝ → ℝ,
        (∀ V ∈ S, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        O a = 1 ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        ContDiffOn ℝ 4 R S ∧ ContDiffOn ℝ 3 P S ∧ ContDiffOn ℝ 3 G S ∧
        (∀ V ∈ S, 0 < G V) ∧ (∀ V ∈ S, 0 < derivWithin R S V) ∧
        ∀ V ∈ S, derivWithin (fun t => Real.log (G t)) S V * derivWithin R S V =
          derivWithin (derivWithin R S) S V + R V*(derivWithin P S V)^2 := by
  obtain ⟨U,hU,_,H⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  obtain ⟨epsCap,hepsCap,Hcap⟩ := H uIn huIn V0 hV0
  refine ⟨epsCap,hepsCap,?_⟩
  intro κ Ω2 radius scalar hB0SOL hB0EXTPOS eps heps a L S
  obtain ⟨haIn,ha,_,_,_,_,hLVC,hVC,hstart,_⟩ := Hcap eps heps
  let VC := b0VC n Λ a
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
  obtain ⟨_,_,O,OB,R,P,G,_,_,hOp,hOa,hOd,_,_,_,_,hOBd,_,_,hR,hP,hG,hRv,hGp,_,
      hLtrace,hRtrace,_,_,_,_,_⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_of_sourceTraces hn1 heps.1
      hVC hV0.1 hstart hr hp hrBar hpBar hrv hrvBar hrmatch hpmatch hrCenter
  refine ⟨haIn,ha,O,R,P,G,?_,hOa,fun V hV => (hLtrace V hV).2.2,hR,hP,hG,hGp,hRv,?_⟩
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

end CriticalCollapse.Prio12
