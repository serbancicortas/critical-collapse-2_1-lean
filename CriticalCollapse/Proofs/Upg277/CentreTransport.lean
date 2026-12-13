module

public import CriticalCollapse.Proofs.Upg277.GaugeTrackedAffine
public import CriticalCollapse.Proofs.Upg277.CentreChartUniform
public import CriticalCollapse.Proofs.Upg277.MainHighBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273 Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual MAIN-to-model transport
(603–608,619–622): all low field tensors and all
inverse-chart inputs are derived from MAIN. One coefficient, fixed
before the datum and high norm, controls the three actual model-gauge
tracked expressions, including both logarithmic slope summands. -/
theorem c3Upg_centreTransport_affine (Λ α M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ρ P : ℝ) (d F : ℝ → ℝ) (X : Triple),
      0 < ρ → MemY3 α ρ d → yNorm α ρ d ≤ M →
      F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ) (Inv216.ballRadius α (cE*M)) (d 0) →
      ContDiffOn ℝ 3 F (Icc 0 (rhoC3Delta Λ α M ρ)) →
      BddAbove (holderSet (α-1/2) (rhoC3Delta Λ α M ρ)
        (iteratedDerivWithin 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))) →
      X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ) →
      ContDiffOn ℝ 4 X.1 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      ContDiffOn ℝ 3 X.2.1 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      ContDiffOn ℝ 3 X.2.2 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      zThree α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X < ⊤ →
      topTripleNorm 3 (deltaJ 0 (rhoC3Delta Λ α M ρ)) X+
        (zThree α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X).toReal ≤ P →
      let δ := rhoC3Delta Λ α M ρ
      let H := fun v => 2*X.1 (v/2,v/2)
      let g := Function.invFunOn H (Icc 0 δ)
      let I := Icc 0 (H δ)
      let S := rhoTDomain (centreTriangle 0 (H δ))
      c3xWeightedDerivativeSize 3 α S (X.2.2 ∘ diagonalGaugeRhoT g)+
      c3xHolderDerivativeSize 4 (α-1/2) S (X.1 ∘ diagonalGaugeRhoT g)+
      c3xHolderDerivativeSize 3 (α-1/2) S (fun q => (X.2.1 ∘ diagonalGaugeRhoT g) q+
        (Real.log (derivWithin g I (q.2-q.1))+Real.log (derivWithin g I (q.2+q.1)))) ≤
        ENNReal.ofReal (A*(1+P)) := by
  obtain ⟨B,U,E,J,hB,hU,hE,hJ,hchart⟩ := c3Upg_centreChart_uniform Λ α M hΛ hα
  let L := 8*bigL2 Λ (Inv216.ballRadius α (cE*M))
  let K := max B L
  have hK : 1 ≤ K := hB.trans (le_max_left _ _)
  obtain ⟨A,hA,htransport⟩ := c3Upg_gauge_tracked_affine α (15/17) 4 K U E J 3 hα
    (by norm_num) (by norm_num) hK hU hE hJ (by norm_num)
  refine ⟨A,hA,?_⟩
  intro ρ P d F X hρ hd hNorm hF hF3 hFH hX hr hw hp hz hP
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  let H := fun v => 2*X.1 (v/2,v/2)
  let g := Function.invFunOn H (Icc 0 δ)
  let I := Icc 0 (H δ)
  let S := rhoTDomain (centreTriangle 0 (H δ))
  let T := deltaJ 0 δ
  have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
  have hi := c3Upg_centreMain_high_inputs hδ hr hw hp hz hP
  have hRZ : zTop 4 α T X.1 < ⊤ := (le_self_add.trans le_self_add).trans_lt hz
  obtain ⟨hg,hg0,hHd,hHd2,hslope,hgl,hgt,hgH,hlog,hlH⟩ :=
    hchart ρ P d F X hρ hd hNorm hF hX hr hRZ hi.2.2.2.2.2.2.2
  have hlow := c3Upg_centreMain_low_tensors hΛ hα hM hρ hF hF3 hFH hX
  have hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I := by
    intro q hq
    change 0 ≤ q.2-q.1 ∧ q.2-q.1 ≤ q.2+q.1 ∧ q.2+q.1 ≤ H δ at hq
    exact ⟨⟨hq.1,hq.2.1.trans hq.2.2⟩,⟨hq.1.trans hq.2.1,hq.2.2⟩⟩
  have hρS : ∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ 4 := by
    intro q hq
    have hh := hcoord q hq
    change 0 ≤ q.2-q.1 ∧ q.2-q.1 ≤ q.2+q.1 ∧ q.2+q.1 ≤ H δ at hq
    exact ⟨by linarith only [hq.2.1],by linarith only [hq.1,hq.2.2,hHd2]⟩
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ 4 := by
    intro x hx y hy
    have hxc := hcoord x hx
    have hyc := hcoord y hy
    have hxρ := hρS x hx
    have hyρ := hρS y hy
    have hr : |x.1-y.1| ≤ 2 := abs_le.mpr ⟨by linarith only [hxc.1.1,hxc.2.2,hyc.1.1,hyc.2.2,hHd2,hxρ.1,hyρ.1],by linarith only [hxc.1.1,hxc.2.2,hyc.1.1,hyc.2.2,hHd2,hxρ.1,hyρ.1]⟩
    have ht : |x.2-y.2| ≤ 2 := abs_le.mpr ⟨by linarith only [hxc.1.1,hxc.2.2,hyc.1.1,hyc.2.2,hHd2,hxρ.1,hyρ.1],by linarith only [hxc.1.1,hxc.2.2,hyc.1.1,hyc.2.2,hHd2,hxρ.1,hyρ.1]⟩
    have hr2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mpr hr
    have ht2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mpr ht
    dsimp [zDist]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by nlinarith only [hr2,ht2,sq_abs (x.1-y.1),sq_abs (x.2-y.2)]⟩
  have hm : MapsTo (diagonalGaugeRhoT g) S T := by
    intro q hq
    have hqI := hcoord q hq
    have hu := hg.mapsTo hqI.1
    have hv := hg.mapsTo hqI.2
    have huv : g (q.2-q.1) ≤ g (q.2+q.1) := hg.strictMonoOn.monotoneOn hqI.1 hqI.2 (by linarith [(hρS q hq).1])
    change 0 ≤ (g (q.2+q.1)-g (q.2-q.1))/2 ∧
      (g (q.2+q.1)-g (q.2-q.1))/2 ≤ δ/2 ∧
      0+(g (q.2+q.1)-g (q.2-q.1))/2 ≤ (g (q.2+q.1)+g (q.2-q.1))/2 ∧
      (g (q.2+q.1)+g (q.2-q.1))/2 ≤ 0+δ-(g (q.2+q.1)-g (q.2-q.1))/2
    exact ⟨by linarith,by linarith [hu.1,hv.2],by linarith [hu.1],by linarith [hv.2]⟩
  exact htransport S T I (Icc 0 δ) g H X.1 X.2.1 X.2.2 P
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hHd)) (uniqueDiffOn_deltaJ 0 hδ)
    (GC3.rhoTDomain_convex (convex_centreTriangle _ _)) (convex_deltaJ 0 δ) (uniqueDiffOn_Icc hHd)
    hg hslope hcoord hρS hdiam hm hr hw hp
    (fun j hj hj4 z hz => (hlow.1 j hj (by omega) z hz).trans (le_max_right _ _))
    (fun j hj hj3 z hz => (hlow.2.1 j hj (by omega) z hz).trans (le_max_right _ _))
    (fun j hj hj3 z hz => (hlow.2.2 j hj (by omega) z hz).trans (le_max_right _ _))
    (fun j hj hj3 z hz => (hgl j hj hj3 z hz).trans (le_max_left _ _)) hi.1
    hi.2.1 (fun z hz => (hi.2.2.1 z hz).trans (by linarith only [hi.1]))
    (fun z hz => (hi.2.2.2.1 z hz).trans (by linarith only [hi.1]))
    hi.2.2.2.2.1 hi.2.2.2.2.2.1 hi.2.2.2.2.2.2.1 hgt hgH hlog hlH

end CriticalCollapse.Upg277
