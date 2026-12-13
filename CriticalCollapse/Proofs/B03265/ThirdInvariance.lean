module

public import CriticalCollapse.Proofs.B03265.ThirdConstants
public import CriticalCollapse.Proofs.B03265.ThirdTrace
public import CriticalCollapse.Proofs.YClass.Y2Cube
public import CriticalCollapse.Proofs.YClass.Y3Restrict

@[expose] public section
namespace CriticalCollapse.B03265
open Set YClass Gt18L2 Core239 Rho254 Rho260 ReadyD179 C3xCont212
open GtCt14 GtCore148 Loc4 Loc4b Loc4Tame157 Flat Abel ZClass
open _root_.CriticalCollapse.Inv

/-- Graph node C3-CT-MAIN/route-banach, invariance step
: the actual cone map
preserves the source ball B³ with its prescribed affine radius, at a
width depending only on the second-order datum bound. -/
theorem thirdTraceBall_invariance {Λ α M M3 ρ L δ : ℝ} {ψ F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (hM3 : 0 ≤ M3)
    (hL : 0 < L) (hL1 : L ≤ 1) (hψ : MemY α L ψ) (hψ3 : MemY3 α L ψ)
    (hψM : yNorm α L ψ ≤ cE*M) (hψM3 : y3Norm α L ψ ≤ cE*M3)
    (hψ1 : ckNorm 1 L ψ ≤ cE*M)
    (hδ : 0 < δ) (hwidth : δ ≤ rhoC3Delta Λ α M ρ) (hdom : 17/32*δ ≤ L)
    (hF : F ∈ thirdTraceBall (α-1/2) δ (Inv216.ballRadius α (cE*M))
      (thirdRadius Λ α M M3) (ψ 0))
    (hX : X ∈ classUJ Λ F 0 δ) :
    let Θ := abelInverse δ (fun v => ψ (centreConeRadius X v)-centreCorrection δ X v)
    Θ ∈ thirdTraceBall (α-1/2) δ (Inv216.ballRadius α (cE*M))
      (thirdRadius Λ α M M3) (ψ 0) ∧
    c3HolderNorm (α-1/2) δ Θ < thirdRadius Λ α M M3 := by
  let K := Inv216.ballRadius α (cE*M)
  let R := thirdRadius Λ α M M3
  let d := δ^(1-(α-1/2))
  let q := kappa3 0 δ F
  let s := etaJ 0 δ α 3 F
  let κ := kappa2 0 δ F
  let η := etaJ 0 δ α 2 F
  let T := tThreeStar Λ α κ η q s
  let S := cSN3 Λ α κ η q s
  let Θ := abelInverse δ (fun v => ψ (centreConeRadius X v)-centreCorrection δ X v)
  have hR := (thirdRadius_bounds (Λ := Λ) (M := M) hα hM3).1
  have hK : 1 ≤ K := Inv216.ballRadius_ge_one hα.1
    (mul_nonneg (by norm_num [cE]) hM)
  have hd0 : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hA : 0 ≤ c3Ab3CA α := zero_le_four.trans (thirdAbelConstant_ge_four hα)
  have hstar : δ ≤ deltaStar Λ α (cE*M) :=
    hwidth.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hd1 : δ ≤ 1 := hstar.trans (min_le_left _ _)
  have hI := (gtCtCore_invariance hΛ hα hL hL1 hψ hψM hδ hstar hdom
    hF.1.1 hF.1.2.1 hF.1.2.2).2 X hX
  obtain ⟨hρ3,hρ0,hρ1,hρ2,hρ3B,hsub,hsubL⟩ := hI.1
  have hlow : Θ ∈ traceBall (α-1/2) δ K (ψ 0) := hI.2.2.2
  have hw := rhoC3_trace_width hα hM hwidth hF.1
  have hFF : ContDiffOn ℝ 3 F (Icc 0 (0+δ)) := by simpa only [zero_add] using hF.2.1
  have hHH : holderSemi1 (α-1/2) (Icc 0 (0+δ))
      (iteratedDerivWithin 3 F (Icc 0 (0+δ))) < ⊤ := by
    simpa only [zero_add] using Inv216.holderSemi1_lt_top hF.2.2.1
  have hAp := C3tr221.c3xAp_apriori hΛ hα.1 hα.2 hδ hFF hHH hw.2.2 X hX
  obtain ⟨hr,_,_,_,htop,_⟩ := hAp
  have hρ4 : ContDiffOn ℝ 4 (centreConeRadius X) (Icc 0 δ) :=
    hr.comp ((contDiffOn_id.div_const 2).prodMk (contDiffOn_id.div_const 2))
      (fun _ hv => Inv216.cone_mem hv)
  have hρH : ckNorm 3 δ (centreConeRadius X) ≤ 1+bigM2 Λ K :=
    third_cone_lower_bound hδ hd1 (by unfold bigM2; positivity) hρ3 hsub hρ1 hρ2 hρ3B
  have hρT : YClass.supNorm δ (iteratedDerivWithin 4 (centreConeRadius X) (Icc 0 δ)) ≤ T := by
    have ht : YClass.supNorm δ (iteratedDerivWithin 4 (centreConeRadius X) (Icc 0 δ)) ≤
        fieldOrderNorm 4 (deltaJ 0 δ) X.1 := third_cone_top_bound hδ hr
    have hnon1 := fieldOrderNorm_nonneg 3 (deltaJ 0 δ) X.2.1
    have hnon2 := fieldOrderNorm_nonneg 3 (deltaJ 0 δ) X.2.2
    dsimp only [T,q,s,κ,η] at *
    simp only [topTripleNorm,Nat.reduceAdd] at htop
    linarith [ENNReal.toReal_nonneg (a := zThree α (deltaJ 0 δ) X)]
  have hρslopes : ∀ v ∈ Icc 0 δ, (1/4:ℝ) ≤ derivWithin (centreConeRadius X) (Icc 0 δ) v ∧
      derivWithin (centreConeRadius X) (Icc 0 δ) v ≤ (1/4:ℝ)⁻¹ := by
    intro v hv
    constructor <;> norm_num <;> linarith [(hρ1 v hv).1,(hρ1 v hv).2]
  have hρend := (y2c_setup hρ4 hδ hρ0 (by norm_num : 0<(1/4:ℝ) ∧ (1/4:ℝ)≤1) hρslopes).2.1
  have hρL : centreConeRadius X δ ≤ L :=
    (hsubL (hsub (mem_image_of_mem _ ⟨hδ.le,le_rfl⟩))).2
  obtain ⟨hψr,hψrN⟩ := memY3_restrict hψ3 hρend hρL
  have hψr1 : ckNorm 1 (centreConeRadius X δ) ψ ≤ cE*M := by
    have hb : ckNorm 1 (centreConeRadius X δ) ψ ≤ ckNorm 1 L ψ := by
      apply ckNorm_le ckNorm_nonneg
      intro j hj v hv
      rw [iteratedDerivWithin_restrict hρend hρL hψ.1 (show j ≤ 2 by omega) hv]
      exact abs_le_ckNorm (hψ.1.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)) hj
        ⟨hv.1,hv.2.trans hρL⟩
    exact hb.trans hψ1
  obtain ⟨hcomp,hcompN⟩ := c3Y2cube_composition hα hψr hρ4 hδ.le hd1 hρ0
    (by norm_num : 0<(1/4:ℝ) ∧ (1/4:ℝ)≤1) hρslopes hρH hρT
  have hcompB : y3Norm α δ (fun v => ψ (centreConeRadius X v)) ≤
      thirdCompositionConstant Λ α M*(cE*M3)+d*T*(cE*M) := by
    refine hcompN.trans ?_
    have hT0 : 0 ≤ T := (YClass.supNorm_nonneg).trans hρT
    have hCY0 : 0 ≤ thirdCompositionConstant Λ α M :=
      zero_le_one.trans (thirdCompositionConstant_ge_one Λ α M)
    change thirdCompositionConstant Λ α M*y3Norm α (centreConeRadius X δ) ψ+
      d*T*ckNorm 1 (centreConeRadius X δ) ψ ≤ _
    exact add_le_add (mul_le_mul_of_nonneg_left (hψrN.trans hψM3) hCY0)
      (mul_le_mul_of_nonneg_left hψr1 (mul_nonneg hd0 hT0))
  have hc := C3tr221.c3Tr_coneTrace_apriori hΛ hα.1 hα.2 hδ hFF hHH hw.2.2 X hX
  have heq : outgoingTraceData (sideS (SmallSet2.Unique.scalarSource 0 δ X)) 0 =
      centreCorrection δ X := by
    funext v
    simp only [outgoingTraceData,outgoingTrace,outgoingTracePoint,centreCorrection,zero_add,sub_zero]
  rw [heq] at hc
  have hcorr : MemY3 α δ (centreCorrection δ X) ∧
      y3Norm α δ (centreCorrection δ X) ≤ 2*(S*d) := by
    exact hc
  obtain ⟨hres,_,_⟩ := c3Ab3_sub_input hδ hcomp hcorr.1
  have hab := C3Ab3Full.c3Ab3 hα hd1 hres
  have hn := (c3Ab3_lowerOrder hα hd1 hcomp hcorr.1).2
  have hn' : c3HolderNorm (α-1/2) δ Θ ≤
      c3Ab3CA α*(thirdCompositionConstant Λ α M*(cE*M3)+d*(T*(cE*M)+2*S)) := by
    refine hn.trans ?_
    have hsum := add_le_add hcompB hcorr.2
    have hmul := mul_le_mul_of_nonneg_left hsum hA
    calc
      _ ≤ c3Ab3CA α*(thirdCompositionConstant Λ α M*(cE*M3)+d*T*(cE*M)+2*(S*d)) := hmul
      _ = _ := by ring
  have hsizes := third_trace_sizes hR hF.2.1 hF.2.2.1 hF.2.2.2
  have hq0 : 0 ≤ q := zero_le_one.trans
    ((le_max_left _ _ : (1:ℝ) ≤ kappa2 0 δ F).trans (le_max_left _ _))
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hm : tThreeStar Λ α κ η q s ≤ tThreeStar Λ α K K q s ∧
      cSN3 Λ α κ η q s ≤ cSN3 Λ α K K q s :=
    thirdConstants_mono hα.2
      (zero_le_one.trans (show 1 ≤ κ from le_max_left _ _)) hw.1
      ENNReal.toReal_nonneg hw.2.1 hq0 hs0
  have haff := thirdConstants_affine_bound (Λ := Λ) hα.2 (zero_le_one.trans hK)
    hq0 hsizes.1 hs0 hsizes.2
  have hTb : T ≤ rhoC3T0 Λ α K+rhoC3T1 α K*R := hm.1.trans haff.1
  have hSb : S ≤ rhoC3S0 Λ α K+rhoC3S1 Λ α K*R := hm.2.trans haff.2
  let c0 := rhoC3T0 Λ α K*(cE*M)+2*rhoC3S0 Λ α K
  let c1 := rhoC3T1 α K*(cE*M)+2*rhoC3S1 Λ α K
  have hE : 0 ≤ cE*M := mul_nonneg (by norm_num [cE]) hM
  have hn'' : c3HolderNorm (α-1/2) δ Θ ≤
      c3Ab3CA α*(thirdCompositionConstant Λ α M*(cE*M3)+d*(c0+c1*R)) := by
    refine hn'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ hd0)) hA)
    calc
      T*(cE*M)+2*S ≤
          (rhoC3T0 Λ α K+rhoC3T1 α K*R)*(cE*M)+
            2*(rhoC3S0 Λ α K+rhoC3S1 Λ α K*R) :=
        add_le_add (mul_le_mul_of_nonneg_right hTb hE)
          (mul_le_mul_of_nonneg_left hSb (by norm_num : (0:ℝ)≤2))
      _ = c0+c1*R := by dsimp only [c0,c1]; ring
  have hc0 : 0 ≤ c0 := by
    have hCA : 0 ≤ cA α := by
      have hden : 0 < 1-α := by linarith [hα.2]
      unfold cA
      positivity
    dsimp only [c0,rhoC3T0,rhoC3S0,tThreeStar,cSN3,pZero,smallL3,z2Star,smallL2,bigL2,bigM2]
    positivity
  have hY : δ ≤ rhoC3DeltaY Λ α M :=
    hwidth.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : d*c3Ab3CA α*(c0+c1) ≤ 1/2 := by
    simpa only [c0,c1,d,K,add_assoc] using thirdDeltaY_bound hα hδ.le hY
  have hstrict : c3HolderNorm (α-1/2) δ Θ < R :=
    third_invariance_arithmetic hR hc0 hA hd0 hsmall
      (by dsimp only [R,thirdRadius]; ring) hn''
  exact ⟨⟨hlow,hab.1,hab.2.2.2.2.2.1,hstrict.le⟩,hstrict⟩

end CriticalCollapse.B03265
