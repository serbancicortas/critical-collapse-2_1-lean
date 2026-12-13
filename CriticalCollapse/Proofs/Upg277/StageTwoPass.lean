module

public import CriticalCollapse.Proofs.Core239.VcRoot
public import CriticalCollapse.Proofs.Core239.GaugeDevelopment
public import CriticalCollapse.Proofs.Rs264.Existence

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull YClass Rs264 Core239 Loc4 GtCt14 ReadyD179 CextO2
open SmallSet2.Unique

/-- Graph node GT-CT-CEXT#stage2, passage back from VC's normalized
chart: the actual extended cone datum and the
normalized old MAIN solution give a positive physical extension,
capped by the original cone width. The new solution agrees with the
old development throughout their overlap. -/
theorem gtCtCext_stage2_pass_of_normalized {Λ R α u eta ell theta : ℝ}
    {d F : ℝ → ℝ} {X : Triple} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (heta : 0 < eta) (hetal : eta < ell)
    (hS : ∀ v ∈ Icc u (u+ell), (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u (u+ell), 0 < partialV D r (u,v))
    (hY : MemY α (r (u,u+ell)) (coneDatum r φ u ell))
    (hθ : 0 < theta) (hF : MemC2Holder (α-1/2) theta F)
    (hX : X ∈ classUJ Λ F 0 theta)
    (hcone : ∀ v ∈ Icc 0 theta,
      X.2.2 (v/2,v/2) = coneDatum r φ u ell (C3xCont212.coneRadius 0 X v))
    (hend : C3xCont212.coneRadius 0 X theta = r (u,u+eta))
    (hgap : C3xCont212.coneRadius 0 X theta < r (u,u+ell))
    (hsmall : theta ≤ vcEtaBar Λ α (kappa2 0 theta F+1)) :
    ∃ eps : ℝ, 0 < eps ∧ eps ≤ ell-eta ∧
      ∃ Ωn rn φn : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (centreTriangle u (u+eta+eps)) Ωn rn φn ∧
        HasRegularCentreOn Λ (centreTriangle u (u+eta+eps)) centerLine Ωn rn ∧
        (∀ p ∈ D ∩ centreTriangle u (u+eta+eps),
          Ωn p=Ω p ∧ rn p=r p ∧ φn p=φ p) := by
  have hell : 0 < ell := heta.trans hetal
  have hF' : MemC2Holder (α-1/2) theta (fun t => F (0+t)) := by simpa only [zero_add] using hF
  have hcone' : ∀ v ∈ Icc 0 (0+theta),
      X.2.2 ((v-0)/2,(0+v)/2) = coneDatum r φ u ell (C3xCont212.coneRadius 0 X v) := by
    simpa only [zero_add,sub_zero] using hcone
  obtain ⟨epsN,G,Y,heps,_,_,_,hYj,heq,hdata,hsol,hRC,_⟩ :=
    ctxVc hΛ hα hθ hF' hX hY le_rfl hcone' (by simpa only [zero_add] using hgap) hsmall
  let bN := theta+epsN
  have hbN : 0 < bN := by dsimp [bN]; positivity
  let OY := fun p => Real.exp (toNullField Y.2.1 p)
  let rY := toNullField Y.1
  let fY := toNullField Y.2.2
  have hs : IsDoubleNullSolution 2 Λ (centreTriangle 0 bN) OY rY fY := by
    simpa only [zero_add] using hsol
  have hc : HasRegularCentreOn Λ (centreTriangle 0 bN) centerLine OY rY := by
    simpa only [zero_add] using hRC
  have hdY : ∀ v ∈ Icc 0 bN, fY (0,v)=coneDatum r φ u ell (rY (0,v)) := by
    intro v hv'
    simpa only [fY,rY,toNullField,Function.comp_apply,rhoTMap,sub_zero,zero_add,add_zero,
      C3xCont212.coneRadius] using hdata v (by simpa only [zero_add] using hv')
  let H := fun s => 2*rY (0,s)
  let V := H bN
  let g := Function.invFunOn H (Icc 0 bN)
  let Om := fun p : ℝ × ℝ => OY (g p.1,g p.2) /
    (derivWithin H (Icc 0 bN) (g p.1)*derivWithin H (Icc 0 bN) (g p.2))
  let rm := fun p : ℝ × ℝ => rY (g p.1,g p.2)
  let fm := fun p : ℝ × ℝ => fY (g p.1,g p.2)
  obtain ⟨_,_,hHg,hH0,hDm,_,_,_⟩ := ctxVc_modelGauge hΛ hbN hs hc
  change IsIncrDiffeoOn 3 H g (Icc 0 bN) (H '' Icc 0 bN) at hHg
  have hm := ctxVc_modelDevelopment hΛ hbN hs hc hdY
  change IsDevelopment 2 Λ (V/2) (coneDatum r φ u ell)
    ((fun p : ℝ × ℝ => (H p.1,H p.2)) '' centreTriangle 0 bN) Om rm fm at hm
  change (fun p : ℝ × ℝ => (H p.1,H p.2)) '' centreTriangle 0 bN=centreTriangle 0 V at hDm
  rw [hDm] at hm
  have hOld : rY (0,theta)=r (u,u+eta) := by
    have hp : (theta/2,theta/2) ∈ deltaJ 0 theta := by
      refine ⟨by positivity,by linarith,by linarith,by linarith⟩
    have hh := heq.1 hp
    change Y.1 (theta/2,theta/2)=X.1 (theta/2,theta/2) at hh
    have hend' : X.1 (theta/2,theta/2)=r (u,u+eta) := by
      simpa only [C3xCont212.coneRadius,zero_add,sub_zero] using hend
    simpa only [rY,toNullField,Function.comp_apply,rhoTMap,sub_zero,zero_add,add_zero] using hh.trans hend'
  have hreach : 2*r (u,u+eta) < V := by
    have hh := hHg.strictMonoOn ⟨hθ.le,by dsimp [bN]; linarith⟩ ⟨hbN.le,le_rfl⟩
      (show theta < bN by dsimp [bN]; linarith)
    change 2*rY (0,theta) < V at hh
    rwa [hOld] at hh
  have hchart := gtCtRs_coneChart hdev hell hS hv
  let h := fun v => 2*r (u,v)
  have hh0 : h u=0 := hchart.2.1
  have hhi : IsIncrDiffeoOn 3 h (Function.invFunOn h (Icc u (u+ell)))
      (Icc u (u+ell)) (h '' Icc u (u+ell)) := hchart.1
  have hEnd : h (u+eta) < h (u+ell) := hhi.strictMonoOn
    ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
  let z := min V (h (u+ell))
  have hzgt : h (u+eta) < z := lt_min hreach hEnd
  have hz0 : 0 ≤ z := by
    have hh := hhi.strictMonoOn.monotoneOn ⟨le_rfl,by linarith⟩
      ⟨by linarith,by linarith⟩ (by linarith : u ≤ u+eta)
    rw [hh0] at hh
    exact hh.trans hzgt.le
  have himg : h '' Icc u (u+ell) = Icc 0 (h (u+ell)) := by
    simpa only [hh0] using hhi.contDiffOn.continuousOn.image_Icc_of_monotoneOn
      (by linarith : u ≤ u+ell) hhi.strictMonoOn.monotoneOn
  have hz : z ∈ h '' Icc u (u+ell) := by rw [himg]; exact ⟨hz0,min_le_right _ _⟩
  obtain ⟨b,hb,hbz⟩ := hz
  have hbold : u+eta < b := by
    by_contra hn
    have hh := hhi.strictMonoOn.monotoneOn hb ⟨by linarith,by linarith⟩ (le_of_not_gt hn)
    rw [hbz] at hh
    exact (not_le_of_gt hzgt) hh
  have hbr : 2*r (u,b) ≤ V := by change h b ≤ V; rw [hbz]; exact min_le_left _ _
  let On := fun p : ℝ × ℝ => Om (h p.1,h p.2)*
    (derivWithin h (Icc u (u+ell)) p.1*derivWithin h (Icc u (u+ell)) p.2)
  let rn := fun p : ℝ × ℝ => rm (h p.1,h p.2)
  let fn := fun p : ℝ × ℝ => fm (h p.1,h p.2)
  have hUb : u < b := by linarith
  have hpull := gtCtRs_pullback hhi hUb hb.2 hh0 hbr hm.2.2.2.2.2.1 (gtCtRs_regularCentre hm)
  have hagree := gtCtRs_agreement hdev hell hS hv hUb hb.2 hbr hm
  have hendb : u+eta+(b-u-eta)=b := by ring
  refine ⟨b-u-eta,by linarith,by linarith [hb.2],On,rn,fn,?_⟩
  rw [hendb]
  exact ⟨hpull.1,hpull.2,hagree⟩

end CriticalCollapse.Upg277
