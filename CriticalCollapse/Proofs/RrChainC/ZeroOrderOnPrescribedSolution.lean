module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry
public import CriticalCollapse.Proofs.RrChainC.IncomingConeAgreement
public import CriticalCollapse.Proofs.RrChainC.BackgroundCenterFromSolution
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.RrChainB.I2MixedCentre
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 B0x287 Elem NCData Rrx294 GammaCe RrChainA Geom Gcc258 LocRi191 BnChainA

/-- STRIP2-Z0 (STRIP2-CLOSE L.54–62). The five coefficient and radius
bounds hold on every supplied bootstrap substrip with the source data
on both edges. The incoming radius is the supplied physical solution's
radius; the first-strip theorem identifies it on the complete ray. -/
theorem strip2Z0_onPrescribedSolution {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsR > 0, epsR ≤ 1/16 ∧
      ∃ A ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      ∀ eps : ℝ,
      0 < eps → eps < epsR → eps < eps1 uIn → uIn ≤ uEps eps →
      let c := b0c n
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      EqOn D.OmegaSq (paperLapse n Ωb) (b0D uIn) →
      EqOn D.radius (fun p => rb (toUV n p)) (b0D uIn) →
      EqOn D.phi (fun p => φb (toUV n p)) (b0D uIn) →
      let Q := kM uIn (uEps eps) (epsilonSeam c Λ eps)
      IsDoubleNullSolution 3 Λ Q D.OmegaEpsSq D.radiusEps D.phiEps →
      HasCenterData Q (phiCenterLog (cEps c eps)) D.OmegaEpsSq D.radiusEps D.phiEps →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      ∀ uStar ∈ Ico uIn (uEps eps), ∀ O R P : ℝ × ℝ → ℝ,
      let G := strip2 uStar (uEps eps) (epsilonVSeam n c Λ eps)
      let a := (cEps c eps)^2
      let gEnd := fun V => E.OmegaEpsSq (uEps eps,V)/
        partialV E.domainEps E.radiusEps (uEps eps,V)
      let rVEnd := fun V => partialV E.domain E.radius (uEps eps,V)
      let ga := stripGammaA Λ a (uEps eps) gEnd
      let va := stripDvRA Λ a (uEps eps) gEnd rVEnd
      IsDoubleNullSolution 3 Λ G O R P →
      (∀ w ∈ Icc (epsilonVSeam n c Λ eps) 0,
        O (uEps eps,w) = E.OmegaEpsSq (uEps eps,w) ∧
        R (uEps eps,w) = E.radiusEps (uEps eps,w) ∧
        P (uEps eps,w) = E.phiEps (uEps eps,w)) →
      (∀ u ∈ Icc uStar (uEps eps),
        O (u,epsilonVSeam n c Λ eps) =
          outgoingJacobian n (epsilonVSeam n c Λ eps)*D.OmegaEpsSq (u,epsilonSeam c Λ eps) ∧
        R (u,epsilonVSeam n c Λ eps) = D.radiusEps (u,epsilonSeam c Λ eps) ∧
        P (u,epsilonVSeam n c Λ eps) = D.phiEps (u,epsilonSeam c Λ eps)) →
      (∀ p ∈ G,
        0 < partialV G R p ∧
        |Real.log ((O p/partialV G R p)/ga p)| ≤ 1/2 ∧
        |Real.log (partialV G R p/va p)| ≤ 1/2) →
      ∀ p ∈ G,
        (|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1))/(2*A) ≤ partialV G R p ∧
        partialV G R p ≤ 2*A*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ∧
        ga p/2 ≤ O p/partialV G R p ∧ O p/partialV G R p ≤ 2*ga p ∧
        |p.1|^(c^2)/(4*A^2) ≤ O p ∧ O p ≤ 4*A^2*|p.1|^(c^2) ∧
        |R p-|p.1|/2| ≤ (2*A*(2+B))*|p.1|^(c^2+2) ∧
        |partialU G R p+1/2| ≤
          (A+|Λ|/2*(4*A^2)*(1/2+2*A*(2+B)))*|p.1|^(c^2+1) := by
  obtain ⟨U1,hU1,e1,he1,_,_,_,_,_,Cr,hCr,Cu,hCu,_,_,_,_,_,_,_,_,_,_,HB1⟩ :=
    RrChainB.rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  obtain ⟨U2,hU2,BG,hBG,HBG⟩ := rr651_sourceComparisons n hn Λ hΛ
  obtain ⟨_,_,K,hK,eW,heW,heW1,HW⟩ := rrP_uniformVSeam hn hΛ
  let U := min 1 (min U1 U2)
  let e := min e1 (min eW (1/16 : ℝ))
  let A1 := 1+Cr+Cu
  have hA1 : 1 ≤ A1 := by dsimp only [A1]; linarith
  let A := 4*(1+A1+BG)
  let B := 4*K^(2*(n : ℝ))
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hA1,hBG]
  have hA0 : 0 < A := by linarith only [hA]
  have hAA : A1 ≤ A := by dsimp only [A]; linarith only [hA1,hBG]
  have hAA4 : 4*A1 ≤ A := by dsimp only [A]; linarith only [hBG]
  have hBGA : BG ≤ A := by dsimp only [A]; linarith only [hA1,hBG]
  have hBGA4 : 4*BG ≤ A := by dsimp only [A]; linarith only [hA1]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨U,lt_min zero_lt_one (lt_min hU1 hU2),min_le_left _ _,
    e,lt_min he1 (lt_min heW (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _),A,hA,B,hB,?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hB0Sol eps heps heCut heps1 hu c D E
    hBgΩ hBgr hBgφ Q hI hIC hradius hlapse
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have hBgC := rr64bW_centerDataFromB0Sol hn hΛ huIn.2 hV0 hB0Sol
  have hBgSol := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0 hB0Sol.1).1
  have hSol := gtContU_solution_two (GarfProv.solution_congr hBgΩ hBgr hBgφ hBgSol)
  have hData : HasCenterData (b0D uIn) (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    refine ⟨fun p hp => by rw [hBgr hp]; exact hBgC.1 p hp,?_⟩
    intro p hp hEq
    rw [Calc.partialV_congr hBgr hp,hBgφ hp,Calc.partialU_congr hBgφ hp,
      Calc.partialV_congr hBgφ hp,hBgΩ hp,Calc.partialU_congr hBgΩ hp,Calc.partialV_congr hBgΩ hp]
    exact hBgC.2 p hp hEq
  have hu1 : uIn ∈ Ico (-U1) 0 :=
    ⟨by have H1 : U ≤ U1 := (min_le_right _ _).trans (min_le_left _ _)
        linarith only [huIn.1,H1],huIn.2⟩
  have hu2 : uIn ∈ Ico (-U2) 0 :=
    ⟨by have H2 : U ≤ U2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith only [huIn.1,H2],huIn.2⟩
  have he16 : eps ≤ 1/16 := heCut.le.trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have heW' : eps ≤ eW := heCut.le.trans
    ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hIReg,hID,hCI,hCone,hQ,hSD,hS,
    _,hRows,_,_,_,_⟩ := HB1 uIn hu1 V0 hV0 Ωb rb φb hB0Sol.1 hBgC eps
      ⟨heps,lt_min (heCut.trans_le (min_le_left _ _)) heps1⟩
  let t := uEps eps
  let v := epsilonSeam c Λ eps
  have htv : t < v := by
    have hη := hMix.eta_pos
    have hX := hMix.eta_right
    change 0 < η at hη
    change t+η ≤ v at hX
    linarith only [hη,hX]
  have hv : v < 0 := E.hvC.2
  have hQdiff := gtContU_uniqueDiff_kM hMix.u_lt htv
  have hDevQ := Model2.isDoubleNullSolution_mono dev.solution hQ hQdiff
  have hDevC := hasCenterData_restrict (gtContU_solution_two dev.solution)
    (RrChainB.rr63Dc2I2_mixedFullCentre hΛ (uEps_neg heps) hMix dev hMax) hQ hQdiff
  have hOutR w (hw : w ∈ Icc t v) : dev.radius (t,w) = D.radiusEps (t,w) := by
    have hPt : (t,w) ∈ b0D uIn := ⟨hu,hw.1,hw.2.trans_lt hv⟩
    exact (hCone w ⟨hu,le_rfl,hw.1,hw.2⟩).1.trans
      ((hBgr hPt).symm.trans (D.radius_data w ⟨hw.1,hw.2.trans_lt hv⟩).symm)
  have hOutP w (hw : w ∈ Icc t v) : dev.scalar (t,w) = D.phiEps (t,w) := by
    have hPt : (t,w) ∈ b0D uIn := ⟨hu,hw.1,hw.2.trans_lt hv⟩
    exact (hCone w ⟨hu,le_rfl,hw.1,hw.2⟩).2.trans
      ((congrArg ((1-eps)*·) (hBgφ hPt).symm).trans (D.scalar_data w ⟨hw.1,hw.2.trans_lt hv⟩).symm)
  have hOutRV w (hw : w ∈ Icc t v) : 0 < partialV Q D.radiusEps (t,w) := by
    have hDeriv := GammaCe.partialV_eq_of_scaled_cone_data htv
      (fun z hz => D.cone z ⟨hz.1,hz.2.trans_lt hv⟩)
      (fun z hz => show (t,z) ∈ Q from ⟨hu,le_rfl,hz.1,hz.2⟩)
      (D.solution.2.2.2.1.differentiableOn (by norm_num))
      (hI.2.2.2.1.differentiableOn (by norm_num)) (c := 1)
      (fun z hz => by rw [one_mul]; exact D.radius_data z ⟨hz.1,hz.2.trans_lt hv⟩) hw
    rw [hDeriv,one_mul]
    exact D.dRadius_pos w ⟨hw.1,hw.2.trans_lt hv⟩
  have hSame := (strip2Z0_incomingAgreement hΛ hMix.u_lt htv
    hDevQ hDevC hI hIC hOutR hOutP hOutRV).2.1
  have HBg := (HBG c eps uIn V0 hc heps he16 hu2 hu hV0.le D E
    hSol hData hradius hlapse).2.2
  have hVC := rrP_actualVSeamUnit D E heps
  have hWidth := HW c eps hc heps heW'
  have hpar := rrP_parameterShifts (rrP_sourceParameterBounds hn hc).1
    (rrP_sourceParameterBounds hn hc).2 heps.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith [hpar.2.2.2.1])
  have hc1 : c^2 ≤ 1 := (rrP_sourceParameterBounds hn hc).2.le
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  intro uStar huStar O R P G a gEnd rVEnd ga va hBootSol _hOut hIn hBoot p hp
  have hN u (hu' : u ∈ Icc uStar t) :
      R (u,epsilonVSeam n c Λ eps) = dev.radius (u,v) :=
    (hIn u hu').2.1.trans (hSame ⟨huStar.1.trans hu'.1,hu'.2,hu'.2.trans htv.le,le_rfl⟩).symm
  have hpBg : p ∈ strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps) :=
    ⟨huStar.1.trans hp.1,hp.2⟩
  have hpU : p.1 ∈ Icc uStar (uEps eps) := ⟨hp.1,hp.2.1⟩
  have hu0 : p.1 < 0 := hp.2.1.trans_lt (uEps_neg heps)
  have hU0 : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hUle : |p.1| ≤ 1 := by
    rw [abs_of_neg hu0]
    have hU1' : U ≤ 1 := min_le_left _ _
    linarith only [hpBg.1,huIn.1,hU1']
  have hTU : |uEps eps| ≤ |p.1| := by
    rw [abs_of_neg (uEps_neg heps),abs_of_neg hu0]
    linarith only [hp.2.1]
  have hcone : ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, (p.1,V) ∈ G :=
    fun V hV => ⟨hp.1,hp.2.1,hV⟩
  have happrox : ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      (|p.1|^(c^2+2)+|V|^(2*(n : ℝ)-1))/A ≤ va (p.1,V) ∧
      va (p.1,V) ≤ A*(|p.1|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ∧
      |p.1|^(c^2)/(A*(|p.1|^(c^2+2)+|V|^(2*(n : ℝ)-1))) ≤ ga (p.1,V) ∧
      ga (p.1,V) ≤ A*|p.1|^(c^2)/(|p.1|^(c^2+2)+|V|^(2*(n : ℝ)-1)) := by
    intro V hV
    have row := HBg (p.1,V) ⟨hpBg.1,hpBg.2.1,hV⟩
    have shift := strip2Z0_sourcePower hn hc heps he16 hTU hUle 0
    simp only [add_zero] at shift
    exact strip2Z0_sourceCoefficients hU0 (by positivity) hBG hA0 hBGA hBGA4 shift
      ⟨row.2.2.2.2.1,row.2.2.2.2.2.1⟩
      ⟨row.2.2.2.2.2.2.1,row.2.2.2.2.2.2.2⟩
  have hN1 : ∀ u ∈ Icc uStar (uEps eps),
      (u,epsilonSeam c Λ eps) ∈ firstStrip c Λ uIn eps := by
    intro u hu'
    exact strip2Z0_incomingInFirstStrip hΛ hce heps
      ⟨huStar.1.trans hu'.1,hu'.2⟩
  have hN2 : ∀ u ∈ Icc uStar (uEps eps),
      (u,epsilonVSeam n c Λ eps) ∈ G :=
    fun u hu' => ⟨hu'.1,hu'.2,le_rfl,hVC.1.le⟩

  have hq := hN1 p.1 hpU
  have rowN := hRows (p.1,v) hq
  have hRu := Model2.partialU_subset hSD hS.2.1 hq
    (dev.solution.2.2.2.1.differentiableOn (by norm_num) _ (hSD hq))
  have hdu := strip2Z0_incomingPartial huStar.2 hN1 hN2
    (hS.2.2.2.1.differentiableOn (by norm_num))
    (hBootSol.2.2.2.1.differentiableOn (by norm_num)) hN hpU
  have hdatum : |R (p.1,epsilonVSeam n c Λ eps)-|p.1|/2| ≤ A*|p.1|^(c^2+2) ∧
      |partialU G R (p.1,epsilonVSeam n c Λ eps)+1/2| ≤ A*|p.1|^2 := by
    constructor
    · rw [hN p.1 hpU]
      calc
        _ ≤ A1*|p.1|^((cEps c eps)^2+2) := rowN.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (show Cr ≤ A1 by dsimp [A1]; linarith) (by positivity))
        _ ≤ A1*(4*|p.1|^(c^2+2)) := mul_le_mul_of_nonneg_left
          (strip2Z0_sourcePower hn hc heps he16 hTU hUle 2).2 (by linarith only [hA1])
        _ ≤ A*|p.1|^(c^2+2) := by
          nlinarith only [mul_le_mul_of_nonneg_right hAA4 (Real.rpow_nonneg (abs_nonneg p.1) (c^2+2))]
    · rw [hdu,hRu]
      have hCuA : Cu ≤ A := (show Cu ≤ A1 by dsimp [A1]; linarith).trans hAA
      exact rowN.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hCuA (sq_nonneg _))
  exact strip2Z0_bootstrapSegment hBootSol hA hB hU0 hUle (sq_nonneg c) hc1
    (by linarith only [hnR]) hVC.2
    (strip2Z0_sourceWidth hn hc heps he16 rfl hTU hUle (abs_nonneg _) hK.le hWidth.2.1)
    hcone (fun V hV => by
      rw [RrChainD.strip2_closureInterior huStar.2 hVC.1]
      exact hcone V hV)
    (fun V hV => (hBoot _ (hcone V hV)).1) happrox
    (fun V hV => (hBoot _ (hcone V hV)).2) hdatum p.2 ⟨hp.2.2.1,hp.2.2.2⟩

end CriticalCollapse.RrChainC
