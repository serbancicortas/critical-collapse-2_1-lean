module

public import CriticalCollapse.Proofs.P66ExtA.FullConeCoordinate
public import CriticalCollapse.Proofs.P66ExtA.PerturbedSeamGeometry

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 B0ChainB BnChainA Elem NCData
open scoped ContDiff
set_option autoImplicit false

/-- Proposition 6.5's second-strip chart and Proposition 6.6's outgoing
cone use a single inverse on the interval starting at the perturbed
matching label. The prescribed data on the whole restricted cone have
exactly the lapse shift and scalar rescaling of TeX L.2789–2791. -/
theorem sourceChart_prescribedDatum_from_perturbedSeam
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
    let S := b0Vchart n (vCurveEps (b0c n) Λ ε b)
    let q := b0c n^2
    let D := b0P n a V₀
    let F := fun v => ∫ t in (0 : ℝ)..v,
      (2*|b|^q/Gt36.bondiGamma D Ω r (b,t))^(ε*(2-ε))
    let W := F V₀
    let J := Icc (F S) W
    let V := Function.invFunOn F (Icc S V₀)
    let Vpos := Function.invFunOn (bnTildeV n a V₀ Ω r ε) (Icc 0 V₀)
    a < b ∧ L < S ∧ S < 0 ∧ F S < 0 ∧ 0 < W ∧
    W = bnTildeV n a V₀ Ω r ε V₀ ∧ MapsTo (fun v => (b,v)) (Icc S V₀) D ∧
    ContDiffOn ℝ 4 F (Icc S V₀) ∧ ContDiffOn ℝ 4 V J ∧
    MapsTo V J (Icc S V₀) ∧ RightInvOn V F J ∧ V 0 = 0 ∧ V W = V₀ ∧
    DoubleNull.IsIncrDiffeoOn 4 F V (Icc 0 V₀) (Icc 0 W) ∧
    EqOn V Vpos (Icc 0 W) ∧
    (∀ j ≤ 4, ∀ w ∈ Icc 0 W,
      iteratedDerivWithin j V J w = iteratedDerivWithin j Vpos (Icc 0 W) w) ∧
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
        G (V w)/derivWithin F (Icc S V₀) (V w) = |b|^(-ε*q*(2-ε))*Ω (b,V w)) := by
  obtain ⟨U,hU,hFull⟩ := sourceChart_fullConeCoordinate n hn Λ hΛ
  obtain ⟨δS,hδS,hSeam⟩ := sourceChart_perturbedSeamGeometry n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro a V₀ ha hV₀
  obtain ⟨δC,hδC,hCone⟩ := hFull a V₀ ha hV₀
  refine ⟨min δS δC,lt_min hδS hδC,?_⟩
  intro κ Ω r φ hSolution hPositive ε hε b L S q D F W J V Vpos
  have hεS : ε ∈ Ioo 0 δS := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hεC : ε ∈ Ioo 0 δC := ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨_,_,hLS,hS,hSlice⟩ := hSeam ε hεS
  let I := Icc L V₀
  let K := Icc (F L) W
  let Vfull := Function.invFunOn F I
  obtain ⟨hab,_,hW,hWlabel,hF,hInv,hMono,hMap,hRight,hZero,hEnd,hEqPos,hPosJets,
    hRad,hLapse,hScalar,hData⟩ := hCone κ Ω r φ hSolution hPositive ε hεC
  have hST : S < V₀ := hS.trans hV₀.1
  have hLI : L ∈ I := ⟨le_rfl,hLS.le.trans hST.le⟩
  have hSI : S ∈ I := ⟨hLS.le,hST.le⟩
  have h0I : (0 : ℝ) ∈ I := ⟨(hLS.trans hS).le,hV₀.1.le⟩
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hFS : F S < 0 := (hMono hSI h0I hS).trans_eq hF0
  have hJK : J ⊆ K := Icc_subset_Icc (hMono hLI hSI hLS).le le_rfl
  have hPJ : Icc 0 W ⊆ J := Icc_subset_Icc hFS.le le_rfl
  have hSmall : Icc S V₀ ⊆ I := Icc_subset_Icc hLS.le le_rfl
  obtain ⟨hMaps,hRight',hEq,hInv',hJets⟩ :=
    sourceIntegral_inverse_at_strip_endpoint hLS.le hST hMono hMap hRight hInv
  have hZero' : V 0 = 0 := (hEq (hPJ ⟨le_rfl,hW.le⟩)).trans hZero
  have hEnd' : V W = V₀ := (hEq (hPJ ⟨hW.le,le_rfl⟩)).trans hEnd
  have hIPos : Icc (0 : ℝ) V₀ ⊆ I := Icc_subset_Icc (hLS.trans hS).le le_rfl
  have hMapPos : MapsTo F (Icc 0 V₀) (Icc 0 W) := by
    intro v hv
    have hFv := hMono.monotoneOn h0I (hIPos hv) hv.1
    exact ⟨hF0 ▸ hFv,hMono.monotoneOn (hIPos hv) (hIPos ⟨hV₀.1.le,le_rfl⟩) hv.2⟩
  have hInvPos : MapsTo V (Icc 0 W) (Icc 0 V₀) := by
    intro w hw
    have hv := hMaps (hPJ hw)
    refine ⟨le_of_not_gt fun hneg => ?_,hv.2⟩
    have hLess := hMono (hSmall hv) h0I hneg
    rw [hRight' (hPJ hw)] at hLess
    change w < F 0 at hLess
    exact (not_lt_of_ge hw.1) (hLess.trans_eq hF0)
  have hLeftPos : LeftInvOn V F (Icc 0 V₀) := by
    intro v hv
    exact hMono.injOn (hIPos (hInvPos (hMapPos hv))) (hIPos hv) (hRight' (hPJ (hMapPos hv)))
  have hDiff : DoubleNull.IsIncrDiffeoOn 4 F V (Icc 0 V₀) (Icc 0 W) :=
    ⟨ordConnected_Icc,ordConnected_Icc,
      ⟨0,⟨le_rfl,hV₀.1.le⟩,V₀,⟨hV₀.1.le,le_rfl⟩,hV₀.1.ne⟩,
      hMapPos,hInvPos,hLeftPos,fun _ hw => hRight' (hPJ hw),hF.mono hIPos,
      hInv'.mono hPJ,hMono.mono hIPos⟩
  refine ⟨hab,hLS,hS,hFS,hW,hWlabel,hSlice a V₀ hab.le hV₀.1.le,hF.mono hSmall,
    hInv',hMaps,hRight',hZero',hEnd',hDiff,?_,?_,?_,?_,?_,?_⟩
  · exact fun w hw => (hEq (hPJ hw)).trans (hEqPos hw)
  · exact fun j hj w hw => (hJets j hj w (hPJ hw)).trans (hPosJets j hj w hw)
  · exact (hRad.mono hJK).congr fun w hw => congrArg (fun t => r (b,t)) (hEq hw)
  · exact (hLapse.mono hJK).congr fun w hw =>
      congrArg (fun t => -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,t))) (hEq hw)
  · exact (hScalar.mono hJK).congr fun w hw => congrArg (fun t => (1-ε)*φ (b,t)) (hEq hw)
  obtain ⟨O,OB,R,Φ,G,hO,hOp,hO0,hOD,hOB,hOBp,hOB0,hOBD,hLeft,hRightData,hChart⟩ := hData
  refine ⟨O,OB,R,Φ,G,hO,hOp,hO0,hOD,hOB,hOBp,hOB0,hOBD,hLeft,hRightData,?_⟩
  intro w hw
  have hv : V w ∈ Icc S V₀ := hMaps hw
  have hFjet : derivWithin F (Icc S V₀) (V w) = derivWithin F I (V w) :=
    ((hF.differentiableOn (by norm_num) (V w) (hSmall hv)).hasDerivWithinAt.mono hSmall).derivWithin
      (uniqueDiffOn_Icc hST (V w) hv)
  have hEqw : V w = Vfull w := hEq hw
  rw [hFjet,hEqw]
  exact hChart w (hJK hw)


/-- Definition 6.1 and P66-APP. Starting with the three prescribed
outgoing fields in the mixed chart, the outgoing change of coordinates
has exactly the native lapse Jacobian and scalar and radius pullbacks.
Both endpoint identities use the within-interval derivative. -/
theorem sourceChart_outgoingDatum_through_mixedChart
    {I J K : Set ℝ} {F V H Hi G R Φ : ℝ → ℝ}
    (hF : DoubleNull.IsIncrDiffeoOn 4 F V I J)
    (hH : DoubleNull.IsIncrDiffeoOn 4 H Hi I K)
    {b : ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hData : ∀ v ∈ I, Ωd (b,H v) * derivWithin H I v = G v ∧
      rd (b,H v) = R v ∧ φd (b,H v) = Φ v) :
    ∀ w ∈ J,
      Ωd (b,H (V w))*derivWithin (H ∘ V) J w = G (V w)/derivWithin F I (V w) ∧
      rd (b,H (V w)) = R (V w) ∧
      φd (b,H (V w)) = Φ (V w) := by
  intro w hw
  have hv := hF.mapsTo_inv hw
  obtain ⟨hG,hR,hΦ⟩ := hData (V w) hv
  have hComp : derivWithin (H ∘ V) J w = derivWithin H I (V w)*derivWithin V J w :=
    ((hH.hasDerivWithinAt (by norm_num) hv).comp w
      (hF.symm.hasDerivWithinAt (by norm_num) hw) hF.mapsTo_inv).derivWithin (hF.uniqueDiffOn' w hw)
  have hInv := hF.derivWithin_inv_mul (by norm_num) hv
  have hRight : F (V w) = w := hF.rightInvOn hw
  rw [hRight] at hInv
  refine ⟨?_,hR,hΦ⟩
  rw [hComp,← mul_assoc,hG]
  exact (eq_div_iff (hF.derivWithin_pos (by norm_num) hv).ne').2 (by rw [mul_assoc,hInv,mul_one])

end CriticalCollapse.P66ExtA
