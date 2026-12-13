module

public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BN_11

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 BnChainB DoubleNull Elem Geom Gt36Q.Gluing

set_option autoImplicit false

/-- The regular centre fixes the integration constant of Ray-v on the
closed model cone, so its lapse is the constraint lapse of the radial datum. -/
private theorem modelConeLapse {Λ T L R : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {d : ℝ → ℝ}
    (hT : 0 < T) (hTL : T < L) (hR : 0 < R) (hRL : 2 * R ≤ L)
    (hs : IsDoubleNullSolution 3 Λ (centreLeftPiece 0 T L) Ω r φ)
    (hc : GluingRegularCentre Λ (centreLeftPiece 0 T L) Ω r)
    (hdata : ∀ W ∈ Icc 0 (2 * R), r (0,W) = W / 2 ∧ φ (0,W) = d (W / 2)) :
    (∀ W ∈ Icc 0 (2 * R), Ω (0,W) = dataOmega2 R d (W / 2)) ∧ Ω (0,0) = 1 := by
  let D := centreLeftPiece 0 T L
  have hcone (W : ℝ) (hW : W ∈ Icc 0 (2 * R)) : (0,W) ∈ D :=
    ⟨⟨le_rfl, hW.1, hW.2.trans hRL⟩, hT.le⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * R) := ⟨le_rfl, by positivity⟩
  have hI : UniqueDiffWithinAt ℝ (Icc 0 (2 * R)) 0 :=
    uniqueDiffOn_Icc (by positivity) _ h0
  have hr0 : partialV D r (0,0) = 1 / 2 := by
    rw [Gt06b.gt06_partialV_eq_derivWithin_trace hI (hs.2.2.2.1.of_le (by norm_num)) h0 hcone]
    exact (((hasDerivWithinAt_id 0 _).div_const 2).congr
      (fun W hW => (hdata W hW).1) (hdata 0 h0).1).derivWithin hI
  obtain ⟨geometry⟩ := C3xK.bn09_triangular_geometry hT hTL
  have hunit := (BPIds2.gt04_centre_firstOrder
    (C3xK.bn09_regularCentre hs hc geometry.sideL geometry.segmentsL) (hcone 0 h0)).2.2.1
  rw [hr0] at hunit
  norm_num at hunit
  have hscalar : EqOn (fun W => φ (0,W)) (fun W => d (W / 2)) (Icc 0 (2 * R)) :=
    fun W hW => (hdata W hW).2
  have hscale (ρ : ℝ) (hρ : ρ ∈ Icc 0 R) : 2 * ρ ∈ Icc 0 (2 * R) :=
    ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hd : ContDiffOn ℝ 1 d (Icc 0 R) := by
    have hφ : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
    refine (hφ.comp (show ContDiffOn ℝ 1 (fun ρ : ℝ => (0,2 * ρ)) (Icc 0 R) by
      fun_prop) (fun ρ hρ => hcone _ (hscale ρ hρ))).congr ?_
    intro ρ hρ
    simpa only [Function.comp_apply, show 2 * ρ / 2 = ρ by ring] using
      (hscalar (hscale ρ hρ)).symm
  have hRay := bn11_cone_ray hR hs hcone (fun W hW => (hdata W hW).1)
  have hLapse := bn11_ray_lapse_eq_dataOmega2 hR hd
    (fun W hW => hs.2.2.2.2.2.1 _ (hcone W hW)) hunit (by
      intro W hW
      simpa only [derivWithin_congr hscalar (hscalar hW)] using hRay W hW)
  refine ⟨?_, hunit⟩
  intro W hW
  have hρ : W / 2 ∈ Icc 0 R := ⟨by linarith [hW.1], by linarith [hW.2]⟩
  simpa only [show 2 * (W / 2) = W by ring] using hLapse (W / 2) hρ

set_option linter.unusedVariables false in
/-- BN-11 in the audited common gauge. The fixed BN-11 premises supply
both developments and the strict initial radial margin from BN-10. -/
theorem BN_11_of_skel (h_BN_10 : Skel.BN_10) : Skel.BN_11 := by
  intro n _hn Λ _hΛ CE _hCE a _ha V₀ _hV₀ V₆ _hV₆ Ωbg rbg φbg
    κ κ₁ VSharp R εFam _hFam ε hε t T cut K ΩB rB φB b D I J old
    hat htb hcut hR hmargin hK hB hcB hpos hMono hmatch ρ₀ ΩF rF φF hdev
    G Gi g gi H Hi Uε PB PF ΩBm ΩFm B F d
  have hatb := hat.trans htb
  have haI : a ∈ I := ⟨le_rfl, hatb.le⟩
  have htI : t ∈ I := ⟨hat.le, htb.le⟩
  have hbI : b ∈ I := ⟨hatb.le, le_rfl⟩
  have hneg : t < 0 := uEps_neg hε.1
  have hcutOld : cut ∈ old := ⟨(b0Vchart_neg hneg).le.trans hcut.1, le_rfl⟩
  have hwidth : rB (t,b) = ρ₀ := (hmatch cut hcutOld).1
  have hSolF : IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle 0 (2 * ρ₀)) ΩF rF φF :=
    hdev.2.2.2.2.2.1
  have hcF : GluingRegularCentre Λ (CentreExt.centreTriangle 0 (2 * ρ₀)) ΩF rF := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      exact (hdev.2.2.2.2.2.2.1 (s,s) hs).2.mpr rfl
    · intro p hp hpLt
      obtain ⟨hge, hz⟩ := hdev.2.2.2.2.2.2.1 p hp
      exact hge.lt_of_ne (fun he => hpLt.ne (hz.mp he.symm))
    · intro s hs
      exact hdev.2.2.2.2.2.2.2.1 (s,s) hs rfl
  obtain ⟨hG, hg, hH, hGa, hH0, hHtop, hBm, hcBm, hFm, hcFm, _⟩ :=
    NonColl.bn11_physicalPiecesInCommonGauge hat htb hB hSolF hcB hcF
      (fun v hv => hpos (a,v) ⟨le_rfl, hat.le, hv.1, hv.2⟩)
      (fun v hv => hpos (t,v) ⟨hat.le, le_rfl, hv.1, hv.2⟩)
      (congrArg (fun x : ℝ => 2 * x) hwidth)
  change IsIncrDiffeoOn 4 G Gi I (Icc 0 (G b)) at hG
  change IsIncrDiffeoOn 4 g gi J (Icc 0 (2 * ρ₀)) at hg
  change G a = 0 at hGa
  have hU : 0 < Uε := hGa ▸ hG.strictMonoOn haI htI hat
  have hUb : Uε < G b := hG.strictMonoOn htI hbI htb
  have hGi0 : Gi 0 = a := by rw [← hGa, hG.leftInvOn haI]
  have hGit : Gi Uε = t := hG.leftInvOn htI
  have hg0 : g t = 0 := by
    change 2 * rB (t,t) = 0
    rw [hcB.radiusZero t ⟨hat.le, le_rfl, le_rfl, htb.le⟩, mul_zero]
  have htrace (v : ℝ) (hv : v ∈ J) :
      rF (0,g v) = rB (t,v) ∧ φF (0,g v) = φB (t,v) := by
    let V := invFunOn K old v
    have hV : V ∈ old := hK.mapsTo_inv hv
    have hm := hmatch V hV
    rw [hK.rightInvOn hv] at hm
    have hVcone : V ∈ CextO.forwardConeInterval n V₀ ε :=
      ⟨hV.1, hV.2.trans hcut.2⟩
    have hcone : (0,g v) ∈ initialCone ρ₀ := ⟨rfl, hg.mapsTo hv⟩
    obtain ⟨hr, hφ⟩ := Gt06b.gt06_coneRadiusAndScalar hdev hcone
    change rF (0,g v) = g v / 2 at hr
    change φF (0,g v) = CextO.forwardDatum n rbg φbg V₀ ε (g v / 2) at hφ
    have hrad : g v / 2 = rB (t,v) := by dsimp [g]; ring
    rw [hrad] at hr hφ
    rw [hφ, hm.1, CextO.forwardDatum, CextO.forwardAreaInverse,
      hMono.injOn.leftInvOn_invFunOn hVcone]
    exact ⟨hr.trans hm.1, hm.2.symm⟩
  have hShared (W : ℝ) (hW : W ∈ Icc Uε (G b)) :
      rB (PB (Uε,W)) = rF (PF (Uε,W)) ∧ φB (PB (Uε,W)) = φF (PF (Uε,W)) := by
    have hv : Gi W ∈ J := (bn11_restrict_gauge hG ⟨hat.le, htb⟩).mapsTo_inv hW
    obtain ⟨hr, hφ⟩ := htrace (Gi W) hv
    change rB (Gi Uε, Gi W) = rF (g (Gi Uε), g (Gi W)) ∧
      φB (Gi Uε, Gi W) = φF (g (Gi Uε), g (Gi W))
    rw [hGit, hg0]
    exact ⟨hr.symm, hφ.symm⟩
  have hRadial : BijOn (fun v => rB (a,v)) I (Icc 0 (rB (a,b))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨hl, hu⟩ := hG.mapsTo hv
      change 0 ≤ 2 * rB (a,v) at hl
      change 2 * rB (a,v) ≤ 2 * rB (a,b) at hu
      exact ⟨by linarith, by linarith⟩
    · intro v hv w hw he
      exact hG.strictMonoOn.injOn hv hw (congrArg (fun x : ℝ => 2 * x) he)
    · intro ρ hρ
      have hρ' : 2 * ρ ∈ Icc 0 (G b) := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have he := hG.rightInvOn hρ'
      change 2 * rB (a,Gi (2 * ρ)) = 2 * ρ at he
      exact ⟨Gi (2 * ρ), hG.mapsTo_inv hρ', by linarith⟩
  have hDatum (W : ℝ) (hW : W ∈ Icc 0 (2 * R)) :
      rB (PB (0,W)) = W / 2 ∧ φB (PB (0,W)) = d (W / 2) := by
    change rB (Gi 0,Gi W) = W / 2 ∧ φB (Gi 0,Gi W) = d (W / 2)
    rw [hGi0]
    exact bn11_initial_data hG hRadial hmargin.le hW
  obtain ⟨hLapse, hUnit⟩ := modelConeLapse hU hUb hR (by
    change 2 * R ≤ 2 * rB (a,b)
    linarith) hBm hcBm hDatum
  refine ⟨hG, hg, hH, hGa, hH0, hHtop, ?_, hBm, hcBm, hFm, hcFm, hShared, ?_, hUnit⟩
  · intro ξ hξ
    exact congrArg G (hg.leftInvOn hξ)
  · intro W hW
    exact ⟨(hDatum W hW).1, (hDatum W hW).2, hLapse W hW⟩

end CriticalCollapse.Cond
