module

public import CriticalCollapse.Proofs.RiiEps.StripPhysicalDataUniformBackground
public import CriticalCollapse.Proofs.RiiEps.StripPhysicalDispersionTransfer
public import CriticalCollapse.Proofs.RiiEps.StripPhysicalSolutionChart
public import CriticalCollapse.Proofs.RiiEps.StripBondiUniformCharacteristics
public import CriticalCollapse.Proofs.RrChainC.DTSource
public import CriticalCollapse.Proofs.RrChainC.StripA3SourceCutoff

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 B0 B0x287 BnChainA BondiConv2 DoubleNull Elem GammaCe Geom NCData Rrx294
  Gcc258 LocRi191 RrChainA RrChainC RrChainD

/-- RIIE2-M (L.2723–2728), on the prescribed mixed development for
each standing background. The physical dispersion and incoming rows
refer to the same mixed solution, and STRIP2-DT supplies the outgoing
weighted jets of its prescribed data. The standing curve-data bound A
is fixed before the cone and all smallness thresholds. -/
theorem riiE2M_source (n : ℕ) (hn : 4 ≤ n) (Λ η A κ : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsStar > 0, epsStar ≤ 1/16 ∧ ∃ M > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1, ∀ (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsStar (eps1 uIn)),
      let c := b0c n
      let uEnd := uEps eps
      let vE := epsilonSeam c Λ eps
      let VEnd := epsilonVSeam n c Λ eps
      ∃ (I : NonCollapsingInteriorData uEnd eps Λ)
        (E : NonCollapsingExteriorData I vE VEnd V0) (Ωold rold φold : ℝ × ℝ → ℝ),
        I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
        I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
        E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
        (∀ V ∈ Icc VEnd 0, Ωold (uEnd,V) = E.OmegaEpsSq (uEnd,V) ∧
          rold (uEnd,V) = E.radiusEps (uEnd,V) ∧ φold (uEnd,V) = E.phiEps (uEnd,V)) ∧
        (∃ vStar ∈ Ioo vE 0, ∃ XL : ℝ → ℝ × ℝ × ℝ,
          let H := bnc01CommonCoordinate n vStar
          let X := H V0
          let a₀ := phiCenterLog (cEps c eps)
          ∃ d : BackwardDevelopment 3 Λ (kM uIn uEnd X) (dataM uIn uEnd X) centerLine a₀
            (fun p => Real.exp (mixedDatum uEnd a₀ XL p).2.1)
            (fun p => (mixedDatum uEnd a₀ XL p).1)
            (fun p => (mixedDatum uEnd a₀ XL p).2.2),
            IsMaximalBackwardDevelopment d ∧
            ∀ p ∈ strip uIn uEnd VEnd, (p.1,H p.2) ∈ d.domain ∧
              Ωold p = d.lapse (p.1,H p.2)*derivWithin H (Icc VEnd 0) p.2 ∧
              rold p = d.radius (p.1,H p.2) ∧ φold p = d.scalar (p.1,H p.2)) ∧
        IsDoubleNullSolution 3 Λ (strip uIn uEnd VEnd) Ωold rold φold ∧
        let gammaB := fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)
        let w := sourceRenormalizedCoordinate n eps gammaB
        let wEnd := w VEnd
        let wi := Function.invFunOn w (Icc VEnd 0)
        let Omega2 := fun p : ℝ × ℝ =>
          Ωold (p.1,wi p.2) * Real.exp (-coneLogJacobian E (c^2) (wi p.2))
        let r := fun p : ℝ × ℝ => rold (p.1,wi p.2)
        let phi := fun p : ℝ × ℝ => φold (p.1,wi p.2)
        IsDoubleNullSolution 3 Λ (strip uIn uEnd wEnd) Omega2 r phi ∧
        let D := strip uIn uEnd wEnd
        let inv := Function.invFunOn (bondiMap r) D
        let Phi := phi ∘ inv
        let gamma := bondiGamma D Omega2 r ∘ inv
        let bar := bondiGammabar D r ∘ inv
        let N := partialU D phi ∘ inv
        ∀ p ∈ D, let J := fixedUSlice (bondiMap r '' D) p.1
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j (fun rho => gamma (p.1,rho)) J (r p)| ≤
              M*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j (fun rho => bar (p.1,rho)) J (r p)| ≤
              M*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
          |bar (p.1,r p)| ≤ M ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j (fun rho => Phi (p.1,rho)) J (r p)| ≤
              M*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            |iteratedDerivWithin j (fun rho => N (p.1,rho)) J (r p)| ≤
              M*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ)))) ∧
          |N (p.1,r p)| ≤ M*|p.1|^(-(1 : ℝ)) := by
  let c := b0c n
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  obtain ⟨_,_,hMargin,_,_⟩ := strip2B_sourceExponents (eta := η) hn hc
  have hEta : η < 2-alphaC c := by
    have h := (strip2B_A3SourcePowers hn hη hη1).2.1
    rw [hMargin] at h
    exact sub_pos.mp h
  obtain ⟨UB,hUB,_,EB,hEB,hEB16,CD,hCD,CI,hCI,HB⟩ :=
    strip_physical_data_uniform_background n hn Λ η A hΛ hη hη1 hA
  obtain ⟨UD,hUD,ED,hED,CT,hCT,HD⟩ := strip2Dt n hn Λ hΛ A hA
  obtain ⟨UW,hUW,_,EW,hEW,_,_,_,_,_,CR,hCR,HW⟩ :=
    strip2G_wholeConeBackground n hn Λ hΛ A hA
  let AO := max CI (max CT (Real.sqrt CR*CT))
  have hAO : 0 ≤ AO := hCI.le.trans (le_max_left _ _)
  obtain ⟨UC,hUC,hUC1,M,hM,EC,hEC,hEC16,HC⟩ :=
    strip_bondi_from_uniform_characteristics n hn Λ η hΛ hη AO CD hAO hEta
  let U := min (UB/2) (min UC (min UD UW))
  have hU : 0 < U := lt_min (by positivity) (lt_min hUC (lt_min hUD hUW))
  have hUC' : U ≤ UC := (min_le_right _ _).trans (min_le_left _ _)
  let e := min EB (min EC (min ED EW))
  have hEC' : e ≤ EC := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨U,hU,hUC'.trans hUC1,e,lt_min hEB (lt_min hEC (lt_min hED hEW)),
    hEC'.trans hEC16,M,hM,?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hBg hPos hCtr hCurve eps he c' uEnd vE VEnd
  have huB : uIn ∈ Ioo (-UB) 0 := by
    refine ⟨?_,huIn.2⟩
    linarith only [huIn.1,min_le_left (UB/2) (min UC (min UD UW)),hUB]
  have hεB : eps ∈ Ioo (0 : ℝ) (min EB (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))⟩
  obtain ⟨hu,I,E,O,R,F,hID,hIΩ,hIR,hIF,hEDom,hEΩ,hER,hEF,hOut,hDevelop,hSol,hIn,hDisp⟩ :=
    HB uIn huB V0 hV0 κ Ωb rb φb hBg hPos hCtr hCurve eps hεB
  have hSolI : IsDoubleNullSolution 2 Λ (b0D uIn) I.OmegaSq I.radius I.phi := by
    rw [← hID]
    exact gtContU_solution_two I.solution
  have hCtrI : HasCenterData (b0D uIn) (phiCenterLog c) I.OmegaSq I.radius I.phi := by
    rw [hIΩ,hIR,hIF]
    exact hCtr
  have hCurveI : HasCurveCData c Λ uIn (regionI c Λ uIn) A I.OmegaSq I.radius I.phi := by
    rw [hIΩ,hIR,hIF]
    exact hCurve
  have hV (V : ℝ) (hV : V < 0) : b0Vchart n (Eiib299.chartW n (uEnd,V)).2 = V := by
    change b0Vchart n (-|V|^(2*n)) = V
    have hPower : (2*(n : ℝ)) = (↑(2*n) : ℝ) := by push_cast; ring
    simpa only [b0vOfV,hPower,Real.rpow_natCast] using
      b0Vchart_b0vOfV (by omega : 1 ≤ n) hV
  have hR V (_ : V ∈ Icc VEnd 0) (hnV : V < 0) :
      E.radius (uEnd,V) = I.radius (Eiib299.chartW n (uEnd,V)) := by
    simp only [hER,hIR,toUV]
    rw [hV _ hnV]
    rfl
  have hF V (_ : V ∈ Icc VEnd 0) (hnV : V < 0) :
      E.phi (uEnd,V) = I.phi (Eiib299.chartW n (uEnd,V)) := by
    simp only [hEF,hIF,toUV]
    rw [hV _ hnV]
    rfl
  have hO V (_ : V ∈ Icc VEnd 0) (hnV : V < 0) :
      E.OmegaSq (uEnd,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        I.OmegaSq (Eiib299.chartW n (uEnd,V)) := by
    rw [hEΩ,hIΩ]
    change Ωb (uEnd,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1)) *
      (Ωb (uEnd,b0Vchart n (Eiib299.chartW n (uEnd,V)).2) /
      (2*(n : ℝ)*|b0Vchart n (Eiib299.chartW n (uEnd,V)).2|^(2*(n : ℝ)-1)))
    rw [hV _ hnV]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (abs_pos.mpr hnV.ne) (2*(n : ℝ)-1))]
  have hCut (X : ℝ) (hX : U ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans huIn.1,huIn.2⟩
  have hEps (X : ℝ) (hX : e ≤ X) : eps ∈ Ioc (0 : ℝ) X :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans hX)⟩
  have hURest : U ≤ min UD UW := (min_le_right _ _).trans (min_le_right _ _)
  have hERest : e ≤ min ED EW := (min_le_right _ _).trans (min_le_right _ _)
  have hDT := HD c hc uIn (hCut UD (hURest.trans (min_le_left _ _)))
    eps (hEps ED (hERest.trans (min_le_left _ _))) hu.le V0 hV0.1.le I E
    hSolI hCtrI hCurveI hR hF hO
  have hWidth := (HW c hc uIn (hCut UW (hURest.trans (min_le_right _ _)))
    eps (hEps EW (hERest.trans (min_le_right _ _))) hu.le V0 hV0.1.le I E
    hSolI hCtrI hCurveI hR hF hO).2.2.2.2
  have hVE : VEnd < 0 := (rrP_actualVSeamUnit I E he.1).1
  have hDef : VEnd = sourceStripEndpoint n Λ eps := by
    simp only [VEnd,c',epsilonVSeam,epsilonSeam,Eps290.vCurveEps_eq_vCurve,
      cEps,sourceStripEndpoint,sourceConeCutoff,uEps]
  let Q := strip uIn uEnd VEnd
  have hEq : Q = strip2 uIn uEnd VEnd := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩,fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩⟩
  have hSolQ : IsDoubleNullSolution 3 Λ Q O R F := hEq.symm ▸ hSol
  have hRd : DifferentiableOn ℝ R Q :=
    hSolQ.2.2.2.1.differentiableOn (by norm_num)
  have hchart := strip_physical_solution_chart (a := c^2) E hu hVE hV0.1.le hSolQ
  refine ⟨I,E,O,R,F,hID,hIΩ,hIR,hIF,hEDom,hEΩ,hER,hEF,hOut,?_,hSolQ,hchart.1,?_⟩
  · obtain ⟨vStar,hvStar,XL,d,hMax,hFields⟩ := hDevelop
    exact ⟨vStar,hvStar,XL,d,hMax,fun p hp => hFields p (hEq ▸ hp)⟩
  dsimp only
  let gammaB := fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)
  let w := sourceRenormalizedCoordinate n eps gammaB
  let P := strip uIn uEnd (w VEnd)
  let wi := Function.invFunOn w (Icc VEnd 0)
  let Onew := fun p : ℝ × ℝ => O (p.1,wi p.2)*Real.exp (-coneLogJacobian E (c^2) (wi p.2))
  let rnew := fun p : ℝ × ℝ => R (p.1,wi p.2)
  let fnew := fun p : ℝ × ℝ => F (p.1,wi p.2)
  have hN u (hm : u ∈ Icc uIn uEnd) :
      |rnew (u,w VEnd)-|u|/2| ≤ AO*|u|^(c^2+2) ∧
      |partialU P rnew (u,w VEnd)+1/2| ≤ AO*|u|^(c^2+1) ∧
      |Real.sqrt (rnew (u,w VEnd))*partialU P fnew (u,w VEnd)| ≤ AO*|u|^(-(1 : ℝ)/2) := by
    have hAIn : CI ≤ AO := le_max_left _ _
    have hh := hchart.2 (u,VEnd) ⟨hm,le_rfl,hVE.le⟩
    obtain ⟨h1,h2,h3⟩ := hIn u hm
    have h2' : |partialU Q R (u,VEnd)+1/2| ≤ CI*|u|^(c^2+1) := hEq.symm ▸ h2
    have h3' : |Real.sqrt (R (u,VEnd))*partialU Q F (u,VEnd)| ≤ CI*|u|^(-(1 : ℝ)/2) := hEq.symm ▸ h3
    obtain ⟨_,hRadius,_,hRadiusU,hScalarU⟩ := hh
    change rnew (u,w VEnd) = R (u,VEnd) at hRadius
    change partialU P rnew (u,w VEnd) = partialU Q R (u,VEnd) at hRadiusU
    change partialU P fnew (u,w VEnd) = partialU Q F (u,VEnd) at hScalarU
    rw [hRadius,hRadiusU,hScalarU]
    exact ⟨(h1.trans (mul_le_mul_of_nonneg_right hAIn (by positivity))),
      h2'.trans (mul_le_mul_of_nonneg_right hAIn (by positivity)),
      h3'.trans (mul_le_mul_of_nonneg_right hAIn (by positivity))⟩
  let aE := ((1-eps)*c)^2
  have hDispQ (p : ℝ × ℝ) (hp : p ∈ Q) :
      let d := |p.1|^(aE+2)+|p.2|^((2*(n : ℝ)-1)*(1-eps)^2)
      let g := bondiGamma Q O R
      let Dv := partialV Q R
      |(|p.1|^aE/g p)-(|p.1|^aE/gammaApprox Λ aE uEnd g p)| ≤
        CD*d*|p.1|^(2-alphaC c-η) ∧
      |Dv p-radiusVApprox Λ aE uEnd g Dv p| ≤ CD*d*|p.1|^(2-alphaC c-η) := by
    obtain ⟨hg,hr⟩ := strip_physical_dispersion_transfer (a := aE) E hu.le hVE hV0.1.le
      hRd (fun V hV => ⟨(hOut V hV).1,(hOut V hV).2.1⟩) p hp
    have hp' : p ∈ strip2 uIn uEnd VEnd := hEq ▸ hp
    have h := hDisp p hp'
    rw [← hEq] at h
    dsimp only
    rw [hg,hr]
    constructor
    · calc
        _ ≤ CD*|p.1|^(2-alphaC c-η)*
            (|p.2|^((2*(n : ℝ)-1)*(1-eps)^2)+|p.1|^(aE+2)) := h.2.2.2.2.2.1
        _ = _ := by ring
    · calc
        _ ≤ CD*|p.1|^(2-alphaC c-η)*
            (|p.2|^((2*(n : ℝ)-1)*(1-eps)^2)+|p.1|^(aE+2)) := h.2.2.2.2.2.2
        _ = _ := by ring
  let J := fun V => (2*|uEnd|^(c^2)/gammaB V)^(eps*(2-eps))
  let op := outgoingDerivative eps (c^2) |uEnd| gammaB (Icc VEnd V0)
  let phiTrace := fun V => E.phiEps (uEnd,V)
  let logTrace := fun V => Real.log (E.OmegaEpsSq (uEnd,V)/J V)
  let T := -uEnd
  have hT : 0 < T := neg_pos.mpr I.ha
  have hAbsT : |uEnd| = T := abs_of_neg I.ha
  have hData (V : ℝ) (hm : V ∈ Icc VEnd 0) : let t := |w V|
      |Real.sqrt (E.radiusEps (uEnd,V))*op phiTrace V| ≤ AO*(T^(c^2+3/2)+t^((n : ℝ)-1)) ∧
      |op logTrace V| ≤ AO*(T^(c^2+1)+t^((n : ℝ)-1-(n : ℝ)/(c^2+2))) ∧
      |(op^[2] phiTrace) V| ≤ AO*(T^(2*c^2+2)+t^((n : ℝ)-2)*T^(-(1/2):ℝ)) ∧
      |(op^[2] logTrace) V| ≤ AO*(T^(2*c^2+2)+t^((n : ℝ)-2-(n : ℝ)/(c^2+2))) ∧
      |(op^[3] phiTrace) V| ≤ AO*(T^(3*c^2+3)+t^((n : ℝ)-3)*T^(-(1/2):ℝ)+
        t^((n : ℝ)-2-(n : ℝ)/(c^2+2))*T^(c^2+1)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,hl1,hl2⟩ := hDT V hm
    have hUpper := (hWidth V hm).2.2.2.2.2.1
    have hRUpper : E.radiusEps (uEnd,V) ≤ CR*T := by
      rw [E.radius_data V ⟨hm.1,hm.2.trans hV0.1.le⟩]
      exact (le_abs_self _).trans (hUpper.trans_eq (congrArg (CR * ·) hAbsT))
    have hCT' : CT ≤ AO := (le_max_left _ _).trans (le_max_right _ _)
    have hSCT' : Real.sqrt CR*CT ≤ AO := (le_max_right _ _).trans (le_max_right _ _)
    have enlarge {x W : ℝ} (hx : x ≤ CT*W) (hW : 0 ≤ W) : x ≤ AO*W :=
      hx.trans (mul_le_mul_of_nonneg_right hCT' hW)
    dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩
    · have hp : |op phiTrace V| ≤ CT*(T^(c^2+1)+|w V|^((n : ℝ)-1)*T^(-(1 : ℝ)/2)) := by
        simpa only [← hAbsT,Function.iterate_one,neg_div,op,phiTrace,logTrace,J,w,gammaB,uEnd,VEnd,c',c,sourceRenormalizedCoordinate,tildeV,uEps,sourceConeCutoff] using h1
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      calc
        _ ≤ Real.sqrt (CR*T)*(CT*(T^(c^2+1)+|w V|^((n : ℝ)-1)*T^(-(1 : ℝ)/2))) :=
          mul_le_mul (Real.sqrt_le_sqrt hRUpper) hp (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = (Real.sqrt CR*CT)*(T^(c^2+3/2)+|w V|^((n : ℝ)-1)) := by
          rw [Real.sqrt_mul (zero_le_one.trans hCR),Real.sqrt_eq_rpow T]
          have hpure : T^((1 : ℝ)/2)*T^(c^2+1) = T^(c^2+3/2) := by
            rw [← Real.rpow_add hT]
            (congr 1; ring)
          have hcancel : T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2) = 1 := by
            rw [← Real.rpow_add hT,show (1 : ℝ)/2 + -(1 : ℝ)/2 = 0 by ring, Real.rpow_zero]
          linear_combination (Real.sqrt CR*CT)*hpure +
            (Real.sqrt CR*CT*|w V|^((n : ℝ)-1))*hcancel
        _ ≤ _ := mul_le_mul_of_nonneg_right hSCT' (by positivity)
    · exact enlarge (by simpa only [← hAbsT,Function.iterate_one,neg_div,op,phiTrace,logTrace,J,w,gammaB,uEnd,VEnd,c',c,sourceRenormalizedCoordinate,tildeV,uEps,sourceConeCutoff] using hl1) (by positivity)
    · exact enlarge (by simpa only [← hAbsT,neg_div,op,phiTrace,logTrace,J,w,gammaB,uEnd,VEnd,c',c,sourceRenormalizedCoordinate,tildeV,uEps,sourceConeCutoff] using h2) (by positivity)
    · exact enlarge (by simpa only [← hAbsT,neg_div,op,phiTrace,logTrace,J,w,gammaB,uEnd,VEnd,c',c,sourceRenormalizedCoordinate,tildeV,uEps,sourceConeCutoff] using hl2) (by positivity)
    · exact enlarge (by simpa only [← hAbsT,neg_div,op,phiTrace,logTrace,J,w,gammaB,uEnd,VEnd,c',c,sourceRenormalizedCoordinate,tildeV,uEps,sourceConeCutoff] using h3) (by positivity)
  have ha : c^2 = 1-1/(2*(n : ℝ)) := b0Par_c_sq n hn
  have hTraceR (V : ℝ) (hm : V ∈ Icc VEnd 0) : R (uEnd,V) = E.radius (uEnd,V) :=
    (hOut V hm).2.1.trans (E.radius_data V ⟨hm.1,hm.2.trans hV0.1.le⟩)
  have hNu (U' : ℝ) (hm : U' ∈ Icc (-uEnd) (-uIn)) :
      |Real.sqrt (rnew (-U',w VEnd))*partialU P fnew (-U',w VEnd)| ≤ AO*U'^(-(1 : ℝ)/2) := by
    have hh : -U' ∈ Icc uIn uEnd := ⟨by linarith only [hm.2],by linarith only [hm.1]⟩
    have hU' : 0 ≤ U' := hT.le.trans hm.1
    simpa only [abs_neg,abs_of_nonneg hU'] using (hN _ hh).2.2
  have hEps' := he.2.le.trans ((min_le_left _ _).trans hEC')
  -- The endpoint is the same source seam in both expressions.
  have H := HC uIn (hCut UC hUC') eps V0 I E Onew rnew fnew he.1 hEps' hV0.1.le hu
    hSolI hCtrI hR hO O R
  simp only [← hDef] at H
  exact H hRd hTraceR (fun V hm => (hOut V hm).1)
    (fun p hp => (hchart.2 p hp).2.1)
    (fun p hp => (hchart.2 p hp).1) hchart.1
    hDispQ (fun u hm => by simpa only [← ha] using ⟨(hN u hm).1,(hN u hm).2.1⟩)
    (by simpa only [neg_div,P,w,gammaB,uEnd,uEps,sourceConeCutoff] using hNu)
    (fun V hm => (hchart.2 (uEnd,V) ⟨⟨hu.le,le_rfl⟩,hm⟩).2.2.1.trans (hOut V hm).2.2)
    (fun V hm => by simpa only [← ha,neg_div,op,phiTrace,logTrace,J,w,gammaB,T,uEnd,VEnd,c',uEps,sourceConeCutoff] using hData V hm)

end CriticalCollapse.RiiEps
