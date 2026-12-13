module

public import CriticalCollapse.Proofs.Cxt273.StageOneRestart
public import CriticalCollapse.Proofs.Rho260.Run
public import CriticalCollapse.Proofs.Rho260.Trace
public import CriticalCollapse.Proofs.Pers251.Restriction
public import CriticalCollapse.Proofs.Pers251.EtaBar

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull YClass Rs264 Rho254 Rho260 Core239 Loc4 GtCt14 ReadyD179
open SmallSet2.Unique

/-- Graph node GT-CT-CEXT#stage2, uniform normalized restart inputs
: MAIN's old cone ends at a normalized length
theta at most twice the physical eta. Its centre C2 cap is independent
of eta; its full old cone agrees with the canonical extended datum,
and its endpoint radius is strictly below the extended radius. -/
theorem gtCtCext_stage2_normalized {Λ R α A u eta ell : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (heta : 0 < eta) (hetal : eta < ell)
    (hwidth : eta ≤ v0 Λ α A)
    (hS : ∀ v ∈ Icc u (u+ell), (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u (u+ell), 0 < partialV D r (u,v))
    (hY : MemY α (r (u,u+eta)) (coneDatum r φ u eta))
    (hNorm : yNorm α (r (u,u+eta)) (coneDatum r φ u eta) ≤ A) :
    let K2 := Inv216.ballRadius α (5/2*A)
    ∃ (theta : ℝ) (F : ℝ → ℝ) (X : Triple),
      0 < theta ∧ theta ≤ 2*eta ∧
      MemC2Holder (α-1/2) theta F ∧ kappa2 0 theta F ≤ K2 ∧
      X ∈ classUJ Λ F 0 theta ∧
      (∀ v ∈ Icc 0 theta,
        X.2.2 (v/2,v/2) = coneDatum r φ u ell (C3xCont212.coneRadius 0 X v)) ∧
      C3xCont212.coneRadius 0 X theta = r (u,u+eta) ∧
      C3xCont212.coneRadius 0 X theta < r (u,u+ell) := by
  dsimp only
  have hA : 0 ≤ A := yNorm_nonneg.trans hNorm
  have hell : 0 < ell := heta.trans hetal
  have hold : Icc u (u+eta) ⊆ Icc u (u+ell) := Icc_subset_Icc le_rfl (by linarith)
  have hSold : ∀ v ∈ Icc u (u+eta), (u,v) ∈ D := fun v hv' => hS v (hold hv')
  have hvold : ∀ v ∈ Icc u (u+eta), 0 < partialV D r (u,v) := fun v hv' => hv v (hold hv')
  have hcOld := gtCtRs_coneChart hdev heta hSold hvold
  have hcNew := gtCtRs_coneChart hdev hell hS hv
  have hr0 : 0 < r (u,u+eta) := hcOld.2.2.1
  have hrflat : r (u,u+eta) ≤ eta/2 := by
    have hh := (BpMon4.gt08_radiusFlatBound hdev hΛ (hSold (u+eta) ⟨by linarith,le_rfl⟩)).2
    linarith
  obtain ⟨hv0,hv01,hrun⟩ := gtCtMainRhoExtension_coreRun_nonneg Λ α hΛ hα A hA
  have hr1 : r (u,u+eta) ≤ 1 := by linarith
  obtain ⟨_,_,_,hδ,_,_,_,_,_,F,X,hF,hX,hc3,hc0,hc1,himg,_,hreach,_,hdata,_,_,_,_⟩ :=
    hrun (r (u,u+eta)) (coneDatum r φ u eta) hr0 hr1 hY hNorm
  let δ := deltaStar Λ α (5/2*A)
  have hrend : r (u,u+eta) ∈ Icc 0 (GtCore148.centreConeRadius X δ) :=
    ⟨hr0.le,by linarith⟩
  rw [← himg] at hrend
  obtain ⟨theta,htheta,hθr⟩ := hrend
  have hθ : 0 < theta := by
    by_contra hn
    have he : theta=0 := le_antisymm (le_of_not_gt hn) htheta.1
    rw [he,hc0] at hθr
    linarith
  have hlow := mul_sub_le_sub_of_le_deriv (ℓ := δ) (m := 15/32)
    (a := 0) (b := theta) (hc3.differentiableOn (by norm_num))
    (fun t ht => (hc1 t ht).1) le_rfl hθ.le htheta.2
  rw [hc0,hθr] at hlow
  have hθeta : theta ≤ 2*eta := by linarith
  have hFt := traceBall_restrict hθ htheta.2 hF
  have hκ : kappa2 0 theta F ≤ Inv216.ballRadius α (5/2*A) := by
    apply max_le (Inv216.ballRadius_ge_one hα.1 (by positivity))
    exact (Inv216.fC2Norm_le_ckNorm hFt.1.1).trans
      ((le_add_of_nonneg_right Inv216.norm_two_nonneg_holder).trans hFt.2.2)
  have hXt := Pers251.gtCtPersL_jOpen_classUJ_restrict hθ htheta.2 hX
  have hrmono : MonotoneOn (fun v => r (u,v)) (Icc u (u+eta)) := by
    intro x hx y hy hxy
    have hh := hcOld.1.strictMonoOn.monotoneOn hx hy hxy
    change 2*r (u,x) ≤ 2*r (u,y) at hh
    linarith
  have hrzero : r (u,u)=0 := by linarith [hcOld.2.1]
  have hrc : ContinuousOn (fun v => r (u,v)) (Icc u (u+eta)) :=
    hdev.2.2.2.2.2.1.2.2.2.1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hSold
  have himgold : (fun v => r (u,v)) '' Icc u (u+eta) = Icc 0 (r (u,u+eta)) := by
    simpa only [hrzero] using hrc.image_Icc_of_monotoneOn (by linarith : u ≤ u+eta) hrmono
  have hcm := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hc3.continuousOn
    (fun v hv' => lt_of_lt_of_le (by norm_num : (0:ℝ)<15/32) (hc1 v hv').1)
  have hcone : ∀ v ∈ Icc 0 theta,
      X.2.2 (v/2,v/2) = coneDatum r φ u ell (C3xCont212.coneRadius 0 X v) := by
    intro v hv'
    have hvδ : v ∈ Icc 0 δ := ⟨hv'.1,hv'.2.trans htheta.2⟩
    have hrv : GtCore148.centreConeRadius X v ∈ Icc 0 (r (u,u+eta)) := by
      constructor
      · have hh := hcm.monotoneOn ⟨le_rfl,hδ.le⟩ hvδ hv'.1
        rwa [hc0] at hh
      · rw [← hθr]
        exact hcm.monotoneOn hvδ htheta hv'.2
    rw [hdata v hvδ hrv.2]
    have hrv' := hrv
    rw [← himgold] at hrv'
    obtain ⟨w,hw,hwv⟩ := hrv'
    have hEq := (hcOld.2.2.2.2 w hw).trans (hcNew.2.2.2.2 w (hold hw)).symm
    change r (u,w)=GtCore148.centreConeRadius X v at hwv
    rw [hwv] at hEq
    simpa only [C3xCont212.coneRadius,GtCore148.centreConeRadius,sub_zero,zero_add,add_zero] using hEq
  have hgap : r (u,u+eta) < r (u,u+ell) := by
    have hh := hcNew.1.strictMonoOn ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩
      (show u+eta < u+ell by linarith)
    change 2*r (u,u+eta) < 2*r (u,u+ell) at hh
    linarith
  refine ⟨theta,F,X,hθ,hθeta,?_,hκ,hXt,hcone,?_,?_⟩
  · simpa only [zero_add] using hFt.1
  · simpa only [C3xCont212.coneRadius,GtCore148.centreConeRadius,sub_zero,zero_add,add_zero] using hθr
  · simpa only [C3xCont212.coneRadius,GtCore148.centreConeRadius,sub_zero,zero_add,add_zero] using hθr.trans_lt hgap

end CriticalCollapse.Upg277
