module

public import CriticalCollapse.Proofs.Rho260.C3Width
public import CriticalCollapse.Proofs.Rho260.C3Solution
public import CriticalCollapse.Proofs.Rho260.C3Estimates
public import CriticalCollapse.Proofs.Rho260.Uniqueness

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Core239 Rho254 GtCt14 Loc4 ReadyD179 GtCore148 Abel
open CentreExt SmallSet2.Unique DoubleNull C3Gauge
open C3xCont212 ZClass Loc4b Flat Loc4Tame157
open _root_.CriticalCollapse.Inv

/-- Graph node C3-CT-MAIN#rho-extension (c') (327–334):
for every trace in B_F and every allowed solve width, the actual cone radius
has image in the extended datum interval. -/
theorem c3CtMainRhoExtension_domain {Λ α M ρ δ : ℝ} {φ F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hρ : 0 < ρ)
    (hφ : MemY3 α ρ φ) (hφM : yNorm α ρ φ ≤ M)
    (hδ : 0 < δ) (hw : δ ≤ rhoC3Delta Λ α M ρ)
    (hF : F ∈ traceBall (α-1/2) δ (Inv216.ballRadius α (cE*M)) (φ 0))
    (hX : X ∈ classUJ Λ F 0 δ) :
    centreConeRadius X '' Icc 0 δ ⊆ Icc 0 (2*rhoHat ρ) := by
  have hd := c3CtMainRhoExtension_data hα hρ hφ hφM (le_refl (y3Norm α ρ φ))
  dsimp only at hd
  have hstar : δ ≤ deltaStar Λ α (cE*M) :=
    hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcap : δ ≤ 64/17*rhoHat ρ := hw.trans (min_le_right _ _)
  have hF0 : F 0 = ext3 (rhoHat ρ) φ 0 := hF.2.1.trans hd.2.2.2.2.2.2.2.1.symm
  have hI := (gtCtCore_invariance hΛ hα hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.2.1 hδ
    hstar ((c3CtMainRhoExtension_cap ρ hρ).2.2.2.2 δ hcap) hF.1 hF0 hF.2.2).2 X hX
  obtain ⟨_,_,_,_,_,hsub,hLsub⟩ := hI.1
  exact hsub.trans hLsub

/-- Graph node C3-CT-MAIN#rho-extension (c') (330–348):
every C3,beta fixed trace in the k=2 ball gives a C3 model development with
reach covering min(v_3^0,2rho_*), and its restriction has the original datum,
is unique in the full C2 class, and has the explicitly restricted centre trace.
C3-X(a)–(c), with the restricted-width factors, are exported separately by
c3CtMainRhoExtension_estimates for this same solution. -/
theorem c3CtMainRhoExtension_fixedPoint {Λ α M ρ : ℝ} {φ F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hρ : 0 < ρ)
    (hφ : MemY3 α ρ φ) (hφM : yNorm α ρ φ ≤ M)
    (hF : F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ)
      (Inv216.ballRadius α (cE*M)) (φ 0))
    (hF3 : ContDiffOn ℝ 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))
    (hH3 : BddAbove (holderSet (α-1/2) (rhoC3Delta Λ α M ρ)
      (iteratedDerivWithin 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))))
    (hX : X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ))
    (hfix : EqOn F (abelInverse (rhoC3Delta Λ α M ρ) (fun v =>
      ext3 (rhoHat ρ) φ (centreConeRadius X v)-centreCorrection (rhoC3Delta Λ α M ρ) X v))
      (Icc 0 (rhoC3Delta Λ α M ρ))) :
    let δ := rhoC3Delta Λ α M ρ
    let K := Inv216.ballRadius α (cE*M)
    let h := fun s => 2*toNullField X.1 (0,s)
    let g := Function.invFunOn h (Icc 0 δ)
    let rm := fun p : ℝ × ℝ => toNullField X.1 (g p.1,g p.2)
    let φm := fun p : ℝ × ℝ => toNullField X.2.2 (g p.1,g p.2)
    let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (g p.1,g p.2)) /
      (derivWithin h (Icc 0 δ) (g p.1)*derivWithin h (Icc 0 δ) (g p.2))
    0 < rhoC3V0 Λ α M ∧ 0 < rhoC3VStar Λ α M ρ ∧
    rhoC3VStar Λ α M ρ ≤ 2*ρ ∧ K = 9*cE*Inv216.cA2 α*M+1 ∧
    rhoC3VStar Λ α M ρ ≤ h δ ∧
    ContDiffOn ℝ 4 h (Icc 0 δ) ∧
    IsDevelopment 3 Λ (rhoC3VStar Λ α M ρ/2) φ
      (centreTriangle 0 (rhoC3VStar Λ α M ρ)) Ωm rm φm ∧
    (∀ Ω' r' φ', IsDevelopment 2 Λ (rhoC3VStar Λ α M ρ/2) φ
      (centreTriangle 0 (rhoC3VStar Λ α M ρ)) Ω' r' φ' →
      EqOn (GtMisc.fieldTuple Ωm rm φm) (GtMisc.fieldTuple Ω' r' φ')
        (centreTriangle 0 (rhoC3VStar Λ α M ρ))) ∧
    0 < g (rhoC3VStar Λ α M ρ) ∧ g (rhoC3VStar Λ α M ρ) ≤ δ ∧
    F ∈ traceBall (α-1/2) (g (rhoC3VStar Λ α M ρ)) K (φ 0) ∧
    (∀ s ∈ Icc 0 (g (rhoC3VStar Λ α M ρ)), φm (h s,h s) = F s) ∧
    EqOn (fun p : ℝ × ℝ => φm (h (p.2-p.1),h (p.2+p.1))) X.2.2
      (deltaJ 0 (g (rhoC3VStar Λ α M ρ))) ∧
    (let a := g (rhoC3VStar Λ α M ρ)
    kappa2 0 a F ≤ K ∧
    etaJ 0 a α 2 F ≤ K ∧
      -- (a)
      ContDiffOn ℝ 4 X.1 (deltaJ 0 a) ∧
      ContDiffOn ℝ 3 X.2.1 (deltaJ 0 a) ∧
      ContDiffOn ℝ 3 X.2.2 (deltaJ 0 a) ∧
      -- (b)
      zThree α (deltaJ 0 a) X < ⊤ ∧
      topTripleNorm 3 (deltaJ 0 a) X + (zThree α (deltaJ 0 a) X).toReal ≤
        tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
          (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      x3AlphaNorm α 0 a X.2.2 ≤
        bigL2 Λ (kappa2 0 a F) +
          tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
            (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      fieldCombinedSemi 4 (α-1/2) α (deltaJ 0 a) X.1 +
          fieldCombinedSemi 3 (α-1/2) α (deltaJ 0 a) X.2.1 ≤
        tThreeStar Λ α (kappa2 0 a F) (etaJ 0 a α 2 F)
          (kappa3 0 a F) (etaJ 0 a α 3 F) ∧
      -- (c)
      ContDiffOn ℝ 3 (sideS (SmallSet2.Unique.scalarSource 0 a X)) (deltaJ 0 a) ∧
      zTop 3 α (deltaJ 0 a) (sideS (SmallSet2.Unique.scalarSource 0 a X)) < ⊤ ∧
      x3AlphaNorm α 0 a (sideS (SmallSet2.Unique.scalarSource 0 a X)) ≤
        cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^(1-(α-1/2)) ∧
      cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^(1-(α-1/2)) ≤
        cSN3 Λ α (kappa2 0 a F) (etaJ 0 a α 2 F) (kappa3 0 a F) (etaJ 0 a α 3 F) *
          a^((1-α)/2) ∧
      -- Z₂
      zTwo α (deltaJ 0 a) X ≤
        ENNReal.ofReal (z2Star Λ α (kappa2 0 a F) (etaJ 0 a α 2 F))) := by
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  have hM : 0 ≤ M := yNorm_nonneg.trans hφM
  obtain ⟨hδ00,hδ01,hδ,hv0,hv01,hv⟩ := rhoC3_constants_pos hα hM hρ
  have hd := c3CtMainRhoExtension_data hα hρ hφ hφM (le_refl (y3Norm α ρ φ))
  dsimp only at hd
  have hstar : δ ≤ deltaStar Λ α (cE*M) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hF0 : F 0 = ext3 (rhoHat ρ) φ 0 := hF.2.1.trans hd.2.2.2.2.2.2.2.1.symm
  have hI := (gtCtCore_invariance hΛ hα hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.2.1 hδ
    hstar ((c3CtMainRhoExtension_cap ρ hρ).2.2.2.2 δ (min_le_right _ _)) hF.1 hF0 hF.2.2).2 X hX
  obtain ⟨hC,h0,h1,_,_,_,_⟩ := hI.1
  have hres : ContDiffOn ℝ 1 (fun v => ext3 (rhoHat ρ) φ (centreConeRadius X v)-
      centreCorrection δ X v) (Icc 0 δ) :=
    (hI.2.1.1.1.sub hI.2.2.1.1.1).of_le (by norm_num)
  have hcone := (coneData_iff_fixedPoint hδ hX hres).2 hfix
  have hcone' : ∀ v ∈ Icc 0 δ, toNullField X.2.2 (0,v) =
      ext3 (rhoHat ρ) φ (toNullField X.1 (0,v)) := by
    intro v hv
    simpa only [toNullField,Function.comp,rhoTMap,sub_zero,add_zero,centreConeRadius] using hcone v hv
  have hreach : rhoC3VStar Λ α M ρ ≤ 2*toNullField X.1 (0,δ) := by
    apply rhoC3_reach hρ (hv01.trans (by norm_num))
    have hm := mul_sub_le_sub_of_le_deriv (ℓ := δ) (m := 15/32) (a := 0) (b := δ)
      (hC.differentiableOn (by norm_num)) (fun t ht => (h1 t ht).1) le_rfl hδ.le le_rfl
    rw [h0] at hm
    have he : toNullField X.1 (0,δ) = centreConeRadius X δ := by
      simp [toNullField,Function.comp,rhoTMap,centreConeRadius]
    rw [he]
    linarith
  have hw := (rhoC3_trace_width hα hM le_rfl hF).2.2
  have hF3' : ContDiffOn ℝ 3 F (Icc 0 (0+δ)) := by simpa only [zero_add] using hF3
  have hFH : ZClass.holderSemi1 (α-1/2) (Icc 0 (0+δ))
      (iteratedDerivWithin 3 F (Icc 0 (0+δ))) < ⊤ := by
    simpa only [zero_add] using Inv216.holderSemi1_lt_top hH3
  obtain ⟨hr3,hw3,hp3,_,_⟩ := C3xCont212.c3x_regular hΛ hα.1 hα.2 hδ hF3' hFH hw X hX
  have hs2 : IsDoubleNullSolution 2 Λ (centreTriangle 0 δ)
      (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (toNullField X.2.2) := by
    simpa only [zero_add] using classUJ_isDoubleNullSolution hΛ hδ hX
  have hs3 := classUJ_isDoubleNullSolution_three hΛ hδ hX hr3 hw3 hp3
  have hc : HasRegularCentreOn Λ (centreTriangle 0 δ) centerLine
      (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) := by
    simpa only [zero_add] using classUJ_regularCentre hΛ hδ hX
  have hdev := ctxVc_modelDevelopment hΛ hδ hs2 hc hcone'
  obtain ⟨hC4,_,hdif,hzero,hDm,hsol3,_,_⟩ := c3G_modelGauge hΛ hδ hs3 hc
  change IsIncrDiffeoOn 4 (fun s => 2*toNullField X.1 (0,s))
    (Function.invFunOn (fun s => 2*toNullField X.1 (0,s)) (Icc 0 δ))
    (Icc 0 δ) ((fun s => 2*toNullField X.1 (0,s)) '' Icc 0 δ) at hdif
  have hdev3 := development_upgrade_three hdev hsol3
  dsimp only at hdev3 hDm
  rw [hDm] at hdev3
  have hVρ : rhoC3VStar Λ α M ρ ≤ 2*rhoHat ρ := by
    unfold rhoC3VStar rhoHat
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (min_le_right _ _) ((min_le_left _ _).trans (by linarith))
  have hdata : EqOn (ext3 (rhoHat ρ) φ) φ (Icc 0 (rhoC3VStar Λ α M ρ/2)) :=
    fun x hx => reflExt_of_le (by linarith [hx.2])
  have hrest := isDevelopment_restrict_triangle hdev3 hv (by linarith)
    (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hreach⟩) hdata
  have ht := modelCentreTrace_restrict hδ hF hX hv
    (show IsIncrDiffeoOn 3 _ _ _ _ from
      ⟨hdif.ordConnected,hdif.ordConnected',hdif.nontrivial,hdif.mapsTo,hdif.mapsTo_inv,
        hdif.leftInvOn,hdif.rightInvOn,hdif.contDiffOn.of_le (by norm_num),
        hdif.contDiffOn_inv.of_le (by norm_num),hdif.strictMonoOn⟩) hzero hreach
  have hmodel : EqOn (fun p : ℝ × ℝ => toNullField X.2.2
      (Function.invFunOn (fun s => 2*toNullField X.1 (0,s)) (Icc 0 δ)
        (2*toNullField X.1 (0,p.2-p.1)),
       Function.invFunOn (fun s => 2*toNullField X.1 (0,s)) (Icc 0 δ)
        (2*toNullField X.1 (0,p.2+p.1)))) X.2.2
      (deltaJ 0 (Function.invFunOn (fun s => 2*toNullField X.1 (0,s)) (Icc 0 δ)
        (rhoC3VStar Λ α M ρ))) := by
    intro p hp
    have hu : p.2-p.1 ∈ Icc 0 δ := ⟨by linarith [hp.2.2.1],by linarith [hp.2.2.2,ht.2.1,hp.1]⟩
    have hv : p.2+p.1 ∈ Icc 0 δ := ⟨by linarith [hp.2.2.1,hp.1],by linarith [hp.2.2.2,ht.2.1]⟩
    dsimp only
    rw [hdif.leftInvOn hu,hdif.leftInvOn hv]
    simp only [toNullField,Function.comp,rhoTMap]
    ring
  have hest := c3CtMainRhoExtension_estimates hΛ hα hM le_rfl ht.1 ht.2.1 hF hF3 hH3 hX
  refine ⟨hv0,hv,min_le_right _ _,by unfold Inv216.ballRadius; ring,hreach,hC4,hrest,?_,
    ht.1,ht.2.1,ht.2.2.1,ht.2.2.2,hmodel,hest⟩
  intro Ω' r' φ' hd' p hp
  have hcut : p.2 ≤ 2*(rhoC3VStar Λ α M ρ/2) := by linarith [hp.2.2]
  exact GtCore148.gt19_domainOfDependence hrest hd' (R := rhoC3VStar Λ α M ρ/2)
    (fun _ _ => rfl) ⟨⟨hp,hp⟩,hcut⟩

end CriticalCollapse.Rho260
