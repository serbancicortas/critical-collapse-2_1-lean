module

public import CriticalCollapse.Proofs.P66ExtA.SourceChartSeam
public import CriticalCollapse.Proofs.P66ExtA.Corner

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 B0ChainB BnChainA Elem EpsChainA
open scoped ContDiff
set_option autoImplicit false

/-- The original-chart lapse and radial slope use the same Jacobian
in the negative part of the barred outgoing cone. -/
private theorem negativeCone_logLapseRatio {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ b ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {O : ℝ → ℝ}
    (ha : a < 0) (hV₀ : 0 < V₀)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ) (hb : b ∈ Ico a 0)
    (hLog : ∀ v ∈ Ico b 0,
      Real.log (O v / partialV (b0D a) (fun p => r (toUV n p)) (b,v)) =
        (1-ε)^2 * Real.log (paperLapse n Ω (b,v) /
          partialV (b0D a) (fun p => r (toUV n p)) (b,v)) + ε*(2-ε)*Real.log 2)
    {V : ℝ} (hV : V ∈ Ico (b0VGamma n b) 0) :
    let J := 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)
    Real.log (J*O (GammaCe.inverseOutgoingChart n V) /
        partialV (b0P n a V₀) r (b,V)) =
      (1-ε)^2 * Real.log (Ω (b,V)/partialV (b0P n a V₀) r (b,V)) +
        ε*(2-ε)*Real.log 2 := by
  intro J
  let v := b0vOfV n V
  have hv : v < 0 := b0vOfV_neg hV.2
  have hChart : b0Vchart n v = V := b0Vchart_b0vOfV (by omega) hV.2
  have hbv : b ≤ v := (b0Vchart_le_iff (by omega : 1 ≤ n) hb.2 hv).mp
    (by rw [hChart]; exact hV.1)
  have hp : (b,v) ∈ b0D a := ⟨hb.1,hbv,hv⟩
  have hcast : ((2*n-1 : ℕ) : ℝ) = 2*(n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hJ : 0 < J :=
    mul_pos (mul_pos two_pos hnR) (Real.rpow_pos_of_pos (abs_pos.mpr hV.2.ne) _)
  have hd : partialV (b0D a) (fun p => r (toUV n p)) (b,v) =
      partialV (b0P n a V₀) r (b,V)/J := by
    simpa only [toUV,b0VGamma,hChart,J,hcast] using
      (paperChart_solutionAndPartialV hn ha hV₀ hSol).2 (b,v) hp
  have hω : paperLapse n Ω (b,v) = Ω (b,V)/J := by
    simp only [paperLapse,toUV,hChart,J,hcast]
  have he := hLog v ⟨hbv,hv⟩
  rw [hd,hω,div_div_div_cancel_right₀ hJ.ne'] at he
  rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,← he,div_div_eq_mul_div,mul_comm (O v) J]

/-- Definition 6.1 and P66-JAC in the chart beginning at the vertex.
The inverse is valid on the negative strip as well as on the full
outgoing exterior. The lapse normalized by this chart comes from the
same two-piece characteristic data on the entire closed interval. -/
theorem sourceChart_fullConeCoordinate
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ a V₀ : ℝ, a ∈ Ioo (-U) (0 : ℝ) → V₀ ∈ Ioc (0 : ℝ) 1 →
    ∃ δ > 0, ∀ (κ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n a V₀) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt a V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt a V₀) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2)) →
    ∀ ε ∈ Ioo (0 : ℝ) δ,
    let b := uEps ε
    let L := b0VGamma n b
    let q := b0c n^2
    let D := b0P n a V₀
    let g := fun v => (2*|b|^q/Gt36.bondiGamma D Ω r (b,v))^(ε*(2-ε))
    let F := fun v => ∫ t in (0 : ℝ)..v, g t
    let W := F V₀
    let S := Icc L V₀
    let J := Icc (F L) W
    let V := Function.invFunOn F S
    let P := Icc 0 W
    let Vpos := Function.invFunOn (bnTildeV n a V₀ Ω r ε) (Icc 0 V₀)
    a < b ∧ F L < 0 ∧ 0 < W ∧ F V₀ = bnTildeV n a V₀ Ω r ε V₀ ∧
    ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V J ∧
    StrictMonoOn F S ∧ MapsTo V J S ∧ RightInvOn V F J ∧
    V 0 = 0 ∧ V W = V₀ ∧ EqOn V Vpos P ∧
    (∀ j ≤ 4, ∀ w ∈ P, iteratedDerivWithin j V J w = iteratedDerivWithin j Vpos P w) ∧
    ContDiffOn ℝ 4 (fun w => r (b,V w)) J ∧
    ContDiffOn ℝ 3 (fun w => -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V w))) J ∧
    ContDiffOn ℝ 3 (fun w => (1-ε)*φ (b,V w)) J ∧
    ∃ O OB R Φ G : ℝ → ℝ,
      ContDiffOn ℝ ∞ O (Ico b 0) ∧ (∀ v ∈ Ico b 0, 0 < O v) ∧ O b = 1 ∧
      (∀ v ∈ Ico b 0, HasDerivWithinAt (fun t => Real.log (O t))
        (Eps290.interiorLapseCoefficient b ε (fun t => r (b,b0Vchart n t))
          (fun t => φ (b,b0Vchart n t)) v) (Ico b 0) v) ∧
      ContDiffOn ℝ 3 OB (Icc (b0VC n Λ b) V₀) ∧
      (∀ v ∈ Icc (b0VC n Λ b) V₀, 0 < OB v) ∧
      OB (b0VC n Λ b) = 2*(n:ℝ)*|b0VC n Λ b|^((2*n-1:ℕ):ℝ)*
        O (GammaCe.inverseOutgoingChart n (b0VC n Λ b)) ∧
      (∀ v ∈ Icc (b0VC n Λ b) V₀, HasDerivWithinAt (fun t => Real.log (OB t))
        (Eps290.exteriorLapseCoefficient (b0VC n Λ b) V₀ ε (fun t => r (b,t))
          (fun t => φ (b,t)) v) (Icc (b0VC n Λ b) V₀) v) ∧
      (∀ v ∈ Ico L 0, G v = 2*(n:ℝ)*|v|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n v)) ∧
      (∀ v ∈ Icc (b0VC n Λ b) V₀, G v = OB v) ∧
      (∀ w ∈ J, R (V w) = r (b,V w) ∧ Φ (V w) = (1-ε)*φ (b,V w) ∧
        G (V w)/derivWithin F S (V w) = |b|^(-ε*q*(2-ε))*Ω (b,V w)) := by
  obtain ⟨UG,hUG,_,geo⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  obtain ⟨UD,hUD,data⟩ := bn02_coneData_of_solution n hn Λ hΛ
  refine ⟨min UG UD,lt_min hUG hUD,?_⟩
  intro a V₀ ha hV
  have haG : a ∈ Ioo (-UG) (0 : ℝ) :=
    ⟨(neg_le_neg (min_le_left UG UD)).trans_lt ha.1,ha.2⟩
  have haD : a ∈ Ioo (-UD) (0 : ℝ) :=
    ⟨(neg_le_neg (min_le_right UG UD)).trans_lt ha.1,ha.2⟩
  obtain ⟨eG,heG,hGeo⟩ := geo a haG V₀ hV
  obtain ⟨eD,heD,hData⟩ := data a haD V₀ hV
  refine ⟨min eG eD,lt_min heG heD,?_⟩
  intro κ Ω r φ hSol hExt ε hε b L q D g F W S J V P Vpos
  have hεG : ε ∈ Ioo 0 eG := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hεD : ε ∈ Ioo 0 eD := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hab,hb,_,_,_,_,hVertexMatch,hMatch,hStart,_⟩ := hGeo ε hεG
  have hL : L < 0 := hVertexMatch.trans hMatch
  have hB : b ∈ Ico a 0 := ⟨hab.le,hb⟩
  have hMap : MapsTo (fun v => (b,v)) S D := fun v hv => ⟨hab.le,hb,hv.1,hv.2⟩
  have hm := b0Mono_fromSolution_of_inputs hn hΛ ha.2 hV.1 hSol
  have hPaper := (paperChart_solutionAndPartialV hn ha.2 hV.1 hSol.1).2
  have hSlope (v : ℝ) (hv : v ∈ S) : 0 < partialV D r (b,v) := by
    by_cases hvneg : v < 0
    · let t := b0vOfV n v
      have ht : t < 0 := b0vOfV_neg hvneg
      have hChart : b0Vchart n t = v := b0Vchart_b0vOfV (by omega) hvneg
      have hbt : b ≤ t := (b0Vchart_le_iff (by omega : 1 ≤ n) hb ht).mp (by
        rw [hChart]
        exact hv.1)
      have hp : (b,t) ∈ b0D a := ⟨hab.le,hbt,ht⟩
      have hPos : 0 < partialV (b0D a) (fun p => r (toUV n p)) (b,t) := by
        linarith only [(hm (b,t) hp).2.1]
      rw [hPaper (b,t) hp] at hPos
      have hJac : 0 < 2*(n : ℝ)*|v|^(2*(n:ℝ)-1) := by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        exact mul_pos (mul_pos two_pos hn0) (Real.rpow_pos_of_pos (abs_pos.mpr hvneg.ne) _)
      have hNum : 0 < partialV D r (b,v) := by
        have hh : 0 < partialV D r (b,v)/(2*(n:ℝ)*|v|^(2*(n:ℝ)-1)) := by
          simpa only [D,toUV,b0VGamma,hChart] using hPos
        rcases div_pos_iff.mp hh with h | h
        · exact h.1
        · linarith only [h.2,hJac]
      exact hNum
    · have hp : (b,v) ∈ regionExt a V₀ := ⟨hab.le,hb,le_of_not_gt hvneg,hv.2⟩
      have hSub : regionExt a V₀ ⊆ D := fun p hp =>
        ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
      rw [← Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_regionExt hV.1) hp
        (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (hMap hv))]
      exact (hExt (b,v) hp).2.trans_le (hExt (b,v) hp).1
  obtain ⟨hEq,hNeg,hPos,hF,hInv,hDer,hMaps,hRight,hZero,hEnd,hSeam,hJets⟩ :=
    sourceChart_inverse_acrossZero hε.1 hV.1 hL hSol.1 hMap hSlope
  have hW : W = bnTildeV n a V₀ Ω r ε V₀ := hEq ⟨hV.1.le,le_rfl⟩
  have hPosΩ (v : ℝ) (hv : v ∈ S) : 0 < Ω (b,v) :=
    hSol.1.2.2.2.2.2.1 _ (hMap hv)
  have hGP (v : ℝ) (hv : v ∈ S) : 0 < g v :=
    Real.rpow_pos_of_pos (div_pos
      (mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _))
      (div_pos (hPosΩ v hv) (hSlope v hv))) _
  have hMono : StrictMonoOn F S := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hF.continuousOn
    intro v hv
    have hvS : v ∈ S := interior_subset hv
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv),hDer v hvS]
    exact hGP v hvS
  have hSlice : MapsTo (fun w => (b,V w)) J D := hMap.comp hMaps
  have hCurve : ContDiffOn ℝ 4 (fun w => (b,V w)) J :=
    contDiffOn_const.prodMk hInv
  have hr := hSol.1.2.2.2.1.comp hCurve hSlice
  have hΩ := hSol.1.2.2.1.comp (hCurve.of_le (by norm_num)) hSlice
  have hω : ContDiffOn ℝ 3 (fun w =>
      -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V w))) J :=
    contDiffOn_const.add (hΩ.log (fun w hw => (hPosΩ _ (hMaps hw)).ne'))
  have hφ : ContDiffOn ℝ 3 (fun w => (1-ε)*φ (b,V w)) J :=
    contDiffOn_const.mul (hSol.1.2.2.2.2.1.comp (hCurve.of_le (by norm_num)) hSlice)
  have hSeam' : EqOn V Vpos P := by
    rw [show P = Icc (0 : ℝ) (bnTildeV n a V₀ Ω r ε V₀) from congrArg (Icc 0) hW]
    exact hSeam
  refine ⟨hab,hNeg,hPos,hW,hF,hInv,hMono,hMaps,hRight,hZero,hEnd,hSeam',?_,
    hr,hω,hφ,?_⟩
  · intro j hj w hw
    have hw' : w ∈ Icc 0 (bnTildeV n a V₀ Ω r ε V₀) := by simpa only [← hW] using hw
    have hJet := hJets j hj w hw'
    change iteratedDerivWithin j V J w = iteratedDerivWithin j Vpos
      (Icc 0 (bnTildeV n a V₀ Ω r ε V₀)) w at hJet
    rw [← hW] at hJet
    exact hJet
  obtain ⟨O,OB,R,Φ,G,_,hRaw,⟨hLogMinus,hLogPlus⟩,⟨_,_,hO0⟩,_,_,
    cO,pO,dO,_,cOB,pOB,OB0,dOB,_,_,_,_,_,pG,hMinus,hPlus⟩ :=
      hData κ Ω r φ hSol hExt ε hεD
  refine ⟨O,OB,R,Φ,G,cO,pO,hO0,dO,cOB,pOB,OB0,dOB,hMinus,hPlus,?_⟩
  intro w hw
  have hv : V w ∈ S := hMaps hw
  have hLog : Real.log (G (V w)/partialV D r (b,V w)) =
      (1-ε)^2 * Real.log (Ω (b,V w)/partialV D r (b,V w)) +
        ε*(2-ε)*Real.log 2 := by
    by_cases h : b0VC n Λ b ≤ V w
    · rw [hPlus _ ⟨h,hv.2⟩]
      exact hLogPlus _ ⟨h,hv.2⟩
    · have hm : V w ∈ Ico L 0 := ⟨hv.1,(lt_of_not_ge h).trans hMatch⟩
      rw [hMinus _ hm]
      exact negativeCone_logLapseRatio hn ha.2 hV.1 hSol.1 hB hLogMinus hm
  refine ⟨(hRaw _ hv).1,(hRaw _ hv).2,?_⟩
  rw [hDer _ hv]
  exact bn02_lapse_rescaling_algebra (hPosΩ _ hv) (pG _ hv) (hSlope _ hv)
    (abs_pos.mpr hb.ne) hLog

/-- P66-JAC and EXT-RECT, restriction of a full integral chart to the
old label at the start of the strip. The inverse and its first four
within derivatives agree on the restricted closed chart, including
the endpoints. -/
theorem sourceIntegral_inverse_at_strip_endpoint
    {L S T : ℝ} {F : ℝ → ℝ} (hLS : L ≤ S) (hST : S < T)
    (hMono : StrictMonoOn F (Icc L T))
    (hMap : MapsTo (Function.invFunOn F (Icc L T)) (Icc (F L) (F T)) (Icc L T))
    (hRight : RightInvOn (Function.invFunOn F (Icc L T)) F (Icc (F L) (F T)))
    (hInv : ContDiffOn ℝ 4 (Function.invFunOn F (Icc L T)) (Icc (F L) (F T))) :
    let V := Function.invFunOn F (Icc L T)
    let Vs := Function.invFunOn F (Icc S T)
    let J := Icc (F L) (F T)
    let Js := Icc (F S) (F T)
    MapsTo Vs Js (Icc S T) ∧ RightInvOn Vs F Js ∧ EqOn Vs V Js ∧
    ContDiffOn ℝ 4 Vs Js ∧
    ∀ j ≤ 4, ∀ w ∈ Js, iteratedDerivWithin j Vs Js w = iteratedDerivWithin j V J w := by
  intro V Vs J Js
  have hS : S ∈ Icc L T := ⟨hLS,hST.le⟩
  have hT : T ∈ Icc L T := ⟨hLS.trans hST.le,le_rfl⟩
  have hL : L ∈ Icc L T := ⟨le_rfl,hLS.trans hST.le⟩
  have hJ : Js ⊆ J := Icc_subset_Icc (hMono.monotoneOn hL hS hLS) le_rfl
  have hRange : MapsTo V Js (Icc S T) := by
    intro w hw
    have hOld := hMap (hJ hw)
    refine ⟨le_of_not_gt fun h => ?_,hOld.2⟩
    exact (not_lt_of_ge hw.1) ((hRight (hJ hw)) ▸ hMono hOld hS h)
  have hEq : EqOn Vs V Js := by
    intro w hw
    have hInj := hMono.injOn.mono (Icc_subset_Icc hLS le_rfl)
    exact (congrArg Vs (hRight (hJ hw))).symm.trans
      (hInj.leftInvOn_invFunOn (hRange hw))
  have hMaps : MapsTo Vs Js (Icc S T) := fun w hw => (hEq hw).symm ▸ hRange hw
  have hRight' : RightInvOn Vs F Js := by
    intro w hw
    rw [hEq hw]
    exact hRight (hJ hw)
  refine ⟨hMaps,hRight',hEq,(hInv.mono hJ).congr hEq,?_⟩
  intro j hj w hw
  have hj' : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
  exact (iteratedDerivWithin_congr hEq hw).trans
    (intervalJets_subset hJ (uniqueDiffOn_Icc (hMono hS hT hST))
      (uniqueDiffOn_Icc (hMono hL hT (hLS.trans_lt hST))) (hInv.of_le hj') hw)

end CriticalCollapse.P66ExtA
