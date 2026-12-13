module

public import CriticalCollapse.Proofs.NonColl.CompactSource
public import CriticalCollapse.Proofs.NonColl.TwoSidedConeJets
public import CriticalCollapse.Proofs.Prio9.OriginalConeExistence
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.NonColl

open Set CentreExt Loc4 Loc4b Bnc181 YClass
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(arXiv v1 L.2439--2383): the source cone prescription has an actual C3
mixed realization. The landed BN-07 construction consumes the outgoing
jets computed from the source background. No mixed solution, transverse
trace, compatibility condition or predecessor conclusion is assumed.
The conclusion retains normalized centre data, every prescribed cone
field and uniqueness among C2 solutions with those same data. -/
theorem nonCollapsingDataDefinition_sourceMixedCorner
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ)
    (hw : ContDiffOn ℝ 3 w (Icc t b))
    (hwp : ∀ v ∈ Icc t b, 0 < w v) (hw0 : w t = 1)
    (hODE : ∀ v ∈ Icc t b,
      HasDerivWithinAt (fun s => Real.log ((w s)^2))
        ((derivWithin (derivWithin (fun s => r (t,s)) (Icc t b)) (Icc t b) v +
          r (t,v)*((1-ε)*derivWithin (fun s => φ (t,s)) (Icc t b) v)^2) /
            derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v) :
    ∃ δ ∈ Ioc (0:ℝ) (min (t-a) (b-t)), ∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (t-δ) t (t+δ)) W R F ∧
      HasCenterData (Geom.kM (t-δ) t (t+δ))
        (fun s => (1-ε)*phiCenterLog c s) W R F ∧
      (∀ y ∈ Icc 0 δ, W (t,t+y) = (w (t+y))^2 ∧
        R (t,t+y) = r (t,t+y) ∧ F (t,t+y) = (1-ε)*φ (t,t+y)) ∧
      (∀ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (Geom.kM (t-δ) t (t+δ)) W' R' F' →
        HasCenterData (Geom.kM (t-δ) t (t+δ))
          (fun s => (1-ε)*phiCenterLog c s) W' R' F' →
        (∀ y ∈ Icc 0 δ, W' (t,t+y) = (w (t+y))^2 ∧
          R' (t,t+y) = r (t,t+y) ∧ F' (t,t+y) = (1-ε)*φ (t,t+y)) →
        EqOn W' W (Geom.kM (t-δ) t (t+δ)) ∧
        EqOn R' R (Geom.kM (t-δ) t (t+δ)) ∧
        EqOn F' F (Geom.kM (t-δ) t (t+δ))) := by
  obtain ⟨η,hη,O,S,Ψ,href,hcref,hmatchData⟩ :=
    nonCollapsingDataDefinition_twoSidedConeJets hat htb hb hΛ hc hε hε2 hs hcs
  let D := centreTriangle (t-η) (t+η)
  let J := Icc (0:ℝ) η
  let rc := fun y => r (t,t+y)
  let pc := fun y => (1-ε)*φ (t,t+y)
  let lc := fun y => Real.log ((w (t+y))^2)
  have hηb : t+η ≤ b := by linarith [hη.2.trans (min_le_right _ _)]
  have hm : MapsTo (fun y => t+y) J (Icc t b) :=
    fun y hy => ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hline : ContDiffOn ℝ ∞ (fun y : ℝ => t+y) J :=
    contDiffOn_const.add contDiffOn_id
  have hmSource : MapsTo (fun v : ℝ => (t,v)) (Icc t b) (centreTriangle a b) :=
    fun v hv => ⟨hat.le,hv.1,hv.2⟩
  have hsourceLine : ContDiffOn ℝ ∞ (fun v : ℝ => (t,v)) (Icc t b) :=
    contDiffOn_const.prodMk contDiffOn_id
  obtain ⟨hrBg,_,hφBg⟩ := nonCollapsingData_smoothFields hs
  have hr : ContDiffOn ℝ ∞ (fun v => r (t,v)) (Icc t b) :=
    hrBg.comp hsourceLine hmSource
  have hφ : ContDiffOn ℝ ∞ (fun v => φ (t,v)) (Icc t b) :=
    hφBg.comp hsourceLine hmSource
  have hbg := hs 3 (by norm_num)
  have hbgLower := LocPos.locexPos (hbg.2.2.2.1.of_le (by norm_num)) hΛ.le
    hbg.2.2.1.continuousOn (fun p hp => (hbg.2.2.2.2.2.1 p hp).le)
    (fun p hp => (hbg.2.2.2.2.2.2 p hp).2.1)
    (fun v hv => (hcs.1 (v,v) ⟨hv.1,le_rfl,hv.2⟩).2.mpr rfl)
    (fun v hv => (hcs.2 (v,v) ⟨hv.1,le_rfl,hv.2⟩ rfl).1)
  have hrv : ∀ v ∈ Icc t b, 0 < derivWithin (fun s => r (t,s)) (Icc t b) v := by
    intro v hv
    have H := nonCollapsingData_affineTraceJets hbg.2.1 (uniqueDiffOn_Icc htb)
      (t,0) (0,1) (by simpa [MapsTo] using hmSource) 1
      (hbg.2.2.2.1.of_le (by norm_num)) v hv
    have HH : derivWithin (fun s => r (t,s)) (Icc t b) v =
        partialV (centreTriangle a b) r (t,v) := by
      simpa [← partialV_eq_dirD,iteratedDerivWithin_one] using H
    rw [HH]
    linarith [(hbgLower (t,v) (hmSource hv)).2.2.1]
  have cr : ContDiffOn ℝ 4 rc J := (hr.comp hline hm).of_le (by simp)
  have cp : ContDiffOn ℝ 3 pc J :=
    (contDiffOn_const.mul (hφ.comp hline hm)).of_le (by simp)
  have hC : ContDiffOn ℝ 3 (fun y => (w (t+y))^2) J :=
    (hw.comp (hline.of_le (by simp)) hm).pow 2
  have cw : ContDiffOn ℝ 3 lc J :=
    hC.log (fun y hy => (sq_pos_of_pos (hwp _ (hm hy))).ne')
  have w0 : lc 0 = 0 := by simp [lc,hw0]
  have ray : ∀ y ∈ J, derivWithin lc J y * derivWithin rc J y =
      derivWithin (derivWithin rc J) J y +
        rc y * (derivWithin pc J y * derivWithin pc J y) := by
    intro y hy
    have H := nonCollapsingData_compactConeRay hη.1 hηb
      (hr.of_le (by simp)) (hφ.of_le (by simp)) hrv hODE y hy
    change derivWithin (derivWithin rc J) J y =
      derivWithin lc J y * derivWithin rc J y - rc y * (derivWithin pc J y)^2 at H
    nlinarith
  have hjets := hmatchData (fun y => (w (t+y))^2) hC
    (fun y hy => sq_pos_of_pos (hwp _ (hm hy))) (by simp [hw0])
    (fun y hy => by have H := ray y hy; dsimp only [rc,pc,lc] at H; nlinarith [H])
  have hmRef : MapsTo (fun y : ℝ => (t,t+y)) J D :=
    fun y hy => ⟨by linarith [hη.1],by linarith [hy.1],by linarith [hy.2]⟩
  have hRefJets (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D) (j : ℕ) :
      iteratedDerivWithin j (fun y => f (t,t+y)) J 0 =
        ((partialV D)^[j] f) (t,t) := by
    have H := nonCollapsingData_affineTraceJets (href 2 (by norm_num)).2.1
      (uniqueDiffOn_Icc hη.1) (t,t) (0,1) (by simpa [MapsTo,J,D] using hmRef)
      j (hf.of_le (by simp)) 0 (left_mem_Icc.mpr hη.1.le)
    simpa [← partialV_eq_dirD] using H
  obtain ⟨hS,_,hΨ⟩ := nonCollapsingData_smoothFields href
  have hjp' : ∀ j ≤ 3, iteratedDerivWithin j pc J 0 =
      ((partialV D)^[j] Ψ) (t,t) := by
    intro j hj
    exact (hjets.1 j (by omega)).trans (hRefJets Ψ hΨ j)
  have hjr' : ∀ j ≤ 4, iteratedDerivWithin j rc J 0 =
      ((partialV D)^[j] S) (t,t) := by
    intro j hj
    exact (hjets.2.1 j hj).trans (hRefJets S hS j)
  have hp : (t,t) ∈ D := ⟨by linarith [hη.1],le_rfl,by linarith [hη.1]⟩
  have r1 : derivWithin rc J 0 = 1/2 := by
    simpa only [iteratedDerivWithin_one,Function.iterate_one] using
      (hjr' 1 (by norm_num)).trans (hcref.2 (t,t) hp rfl).1
  have heO : EqOn (fun p => Real.exp (Real.log (O p))) O D :=
    fun p hp => Real.exp_log ((href 3 (by norm_num)).2.2.2.2.2.1 p hp)
  have hsO := GarfProv.solution_congr heO (fun _ _ => rfl) (fun _ _ => rfl)
    (href 3 (by norm_num))
  have hcO : HasCenterData D (fun s => (1-ε)*phiCenterLog c s)
      (fun p => Real.exp (Real.log (O p))) S Ψ := by
    refine ⟨hcref.1,?_⟩
    intro p hp he
    have H := hcref.2 p hp he
    simpa only [heO hp,partialU_congr heO hp,partialV_congr heO hp] using H
  have hlow := LocPos.locexPos
    ((href 3 (by norm_num)).2.2.2.1.of_le (by norm_num)) hΛ.le
    (href 3 (by norm_num)).2.2.1.continuousOn
    (fun p hp => ((href 3 (by norm_num)).2.2.2.2.2.1 p hp).le)
    (fun p hp => ((href 3 (by norm_num)).2.2.2.2.2.2 p hp).2.1)
    (fun s hs => (hcref.1 (s,s) ⟨hs.1,le_rfl,hs.2⟩).2.mpr rfl)
    (fun s hs => (hcref.2 (s,s) ⟨hs.1,le_rfl,hs.2⟩ rfl).1)
  let KC := ckNorm 3 η pc + ckNorm 3 η lc + ckNorm 4 η rc
  have hKC : 0 ≤ KC :=
    add_nonneg (add_nonneg ckNorm_nonneg ckNorm_nonneg) ckNorm_nonneg
  obtain ⟨δ,hδ,hδη,make⟩ := Prio9.bn07_originalConeExistence
    hΛ hη.1 le_rfl hKC hsO hcO (fun p hp => by
      have H := (hlow p hp).2.1
      linarith [hp.2.1])
  obtain ⟨W,R,F,sol,data,cone,uniq⟩ :=
    make rc lc pc cr cw cp w0 r1 (le_refl KC) hjp' hjr' ray
  have hpos (y : ℝ) (hy : y ∈ Icc 0 δ) : 0 < (w (t+y))^2 :=
    sq_pos_of_pos (hwp _ (hm ⟨hy.1,hy.2.trans hδη⟩))
  refine ⟨δ,⟨hδ,hδη.trans hη.2⟩,W,R,F,sol,data,?_,?_⟩
  · intro y hy
    simpa only [lc,rc,pc,Real.exp_log (hpos y hy)] using cone y hy
  · intro W' R' F' sol' data' cone'
    apply uniq W' R' F' sol' data'
    intro y hy
    simpa only [lc,rc,pc,Real.exp_log (hpos y hy)] using cone' y hy

end CriticalCollapse.NonColl
