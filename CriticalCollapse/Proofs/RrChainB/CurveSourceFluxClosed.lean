module

public import CriticalCollapse.Proofs.RrChainB.CurveFluxChartEndpoint
public import CriticalCollapse.Proofs.RrChainB.CurveSourceRadiusEndpoint
public import CriticalCollapse.Proofs.RrChainB.CurveSourceScalarEndpoint
public import CriticalCollapse.Proofs.Prio7.LowerRegionIRows

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem Rrx294 MiscBGB RrChainA Ri211 RiEps GammaCe

/-- RR-64-A (C3), all three weighted scalar-flux bounds on the
prescribed matching curve in the real perturbed chart. -/
theorem rr64A_sourceCurveFluxChart {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      let x := ce^2
      let m := 1/(2*(1-x))
      ∃ D : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L,
        D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧ D.domainEps = G ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
        (∀ v, (a,v) ∈ G →
          D.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        ∀ u ∈ Icc uIn a,
          let V := -|vCurveEps c L eps u|^(1/(2*m))
          let J := Icc (-|u|^(1/(2*m))) V
          let R := fun t => D.radiusEps (u,outgoingPowerInverse m t)
          let P := fun t => D.phiEps (u,outgoingPowerInverse m t)
          let F := fun t => Real.sqrt (R t)*derivWithin P J t
          let W := -V
          |F V| ≤ C*W^(m-1) ∧
          |derivWithin F J V| ≤ C*W^(m-2) ∧
          |iteratedDerivWithin 2 F J V| ≤ C*W^(m-3) := by
  intro d uA
  obtain ⟨Cφ,hCφ,Uφ,hUφ,eφ,heφ,Hφ⟩ := rr64A_sourceCurveScalarChartRemainder hn hL
  obtain ⟨Cr,hCr,Ur,hUr,er,her,Hr⟩ := rr64A_sourceCurveRadiusChart hn hL
  obtain ⟨_,_,Ug,hUg,eg,heg,_,Hg⟩ := Prio7.r63b3_rowsOnPrescribedDevelopment hn hL
  let A := max Cr Cφ
  let B := Real.sqrt 8
  let C := A*B+3*A^2*B+A^3*B^3
  have hA : 0 < A := hCr.trans_le (le_max_left _ _)
  have hB : 0 < B := Real.sqrt_pos.mpr (by norm_num)
  have hB1 : 1 ≤ B := by simp [B]
  have hC : 0 < C := by dsimp [C]; positivity
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let U := min (1/2:ℝ) (min Uφ (min Ur Ug))
  let e := min eP (min eφ (min er eg))
  refine ⟨C,hC,U,lt_min (by norm_num) (lt_min hUφ (lt_min hUr hUg)),
    e,lt_min (by dsimp [eP]; positivity) (lt_min heφ (lt_min her heg)),?_⟩
  intro c hc uIn hu eps he a G ce x m
  have hAbs : |uIn| ≤ min U uA := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hUall := hAbs
  simp only [U,le_min_iff] at hUall
  obtain ⟨⟨huHalf,huφ,hur,hug⟩,huA⟩ := hUall
  have heAll := he.2.trans_le (min_le_left e (eps1 uIn))
  simp only [e,lt_min_iff] at heAll
  obtain ⟨heP,heφ',her',heg'⟩ := heAll
  have heIn := he.2.trans_le (min_le_right _ _)
  have heP' : eps ∈ Ioc 0 eP := ⟨he.1,heP.le⟩
  have he16 := heP.le.trans (min_le_left _ _)
  have hCut {T : ℝ} (h : |uIn| ≤ T) : uIn ∈ Ico (-T) 0 := by
    rw [abs_of_neg hu.2] at h
    exact ⟨by linarith only [h],hu.2⟩
  have hCutP : uIn ∈ Ico (-(min 1 uA)) 0 :=
    hCut (le_min (huHalf.trans (by norm_num)) huA)
  have hIn1 : -1 < uIn := by
    rw [abs_of_neg hu.2] at huHalf
    linarith only [huHalf]
  have hIn := ((bn01_between_iff hu.2 hIn1 he.1).mpr heIn).1
  have ha := uEps_neg he.1
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : (3/4:ℝ) < x := hPar.2.2.2.1
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hxlo])
  have hxhi : x < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hm0 : 0 < m := div_pos one_pos (by linarith only [hxhi])
  obtain ⟨D,hDB,hDG,hDC,hData,hTrace,hScalar⟩ :=
    Hφ c hc uIn (hCut (le_min huφ huA)) eps ⟨he.1,lt_min heφ' heIn⟩
  obtain ⟨Dr,_,hDGr,_,hDatar,hTracer,hRadius⟩ :=
    Hr c hc uIn (hCut (le_min hur huA)) eps ⟨he.1,lt_min her' heIn⟩
  change D.domainEps = G at hDG
  change Dr.domainEps = G at hDGr
  have hSol : IsDoubleNullSolution 3 L G D.OmegaEpsSq D.radiusEps D.phiEps := hDG ▸ D.solutionEps
  have hSolr : IsDoubleNullSolution 3 L G Dr.OmegaEpsSq Dr.radiusEps Dr.phiEps := hDGr ▸ Dr.solutionEps
  have hCone v (hv : v ∈ Icc a (epsilonSeam c L eps)) : (a,v) ∈ G := ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hSame := r63b4_prescribedRegionI_eq hL ha hIn.le D.hab hSolr hSol hDatar hData
    (fun v hv => (hTracer v (hCone v hv)).1.trans (hTrace v (hCone v hv)).1.symm)
    (fun v hv => (hTracer v (hCone v hv)).2.trans (hTrace v (hCone v hv)).2.symm)
    (fun v hv => by
      change 0 < partialV G D.radiusEps (a,v)
      rw [← hDG,D.dRadius_eq hv]
      exact D.dRadius_pos v hv)
  have hReq : EqOn Dr.radiusEps D.radiusEps G := fun p hp => (hSame p hp).2.1
  have hRveq : EqOn (partialV G Dr.radiusEps) (partialV G D.radiusEps) G :=
    fun p hp => partialV_congr hReq hp
  have hGeo := Hg c hc uIn hu.2 hug eps he.1 heg' hIn D hDG hData hTrace
  refine ⟨D,hDB,hDG,hDC,hData,hTrace,?_⟩
  intro u huC V J R P F W
  let b := vCurveEps c L eps u
  let p := (u,b)
  let X := |u|
  let Y := |b|
  have hu0 := huC.2.trans_lt ha
  have hb0 : b < 0 := vCurveEps_neg c L eps u hL hce hu0
  have hX : 0 < X := abs_pos.mpr hu0.ne
  have hY : 0 < Y := abs_pos.mpr hb0.ne
  have hV0 : V < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos hY _)
  have hW : 0 < W := neg_pos.mpr hV0
  have hAbsW : |V| = W := abs_of_neg hV0
  have hInv : outgoingPowerInverse m V = b := rrF1ChDef_powerInverse_left hm0 hb0
  obtain ⟨hp,hHalf⟩ := (rr64A_sourceCurveCutoff hn hL).2 c hc uIn hCutP eps heP' u huC
  have hGap : b-u = X-Y := by
    change b-u = |u|-|b|
    rw [abs_of_neg hu0,abs_of_neg hb0]
    ring
  have hUV : u < b := by change Y ≤ X/2 at hHalf; linarith only [hGap,hHalf,hX]
  have hFibre v (hv : v ∈ Icc u b) : (u,v) ∈ G := ⟨huC.1,huC.2,hv.1,hv.2⟩
  obtain ⟨hJ,hRdiff,hRjets⟩ := rr64A_physicalChartJets hUV hb0 hm0 hSol.2.1
    (hSol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 D.radiusEps G) hFibre
  obtain ⟨_,hPdiff,_⟩ := rr64A_physicalChartJets hUV hb0 hm0 hSol.2.1 hSol.2.2.2.2.1 hFibre
  obtain ⟨_,_,hRjets'⟩ := rr64A_physicalChartJets hUV hb0 hm0 hSolr.2.1
    (hSolr.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 Dr.radiusEps G) hFibre
  have hV : V ∈ J := ⟨hJ.le,le_rfl⟩
  obtain ⟨r₁,r₂,_⟩ := hRjets V hV
  obtain ⟨r₁',r₂',_⟩ := hRjets' V hV
  rw [hInv] at r₁ r₂ r₁' r₂'
  rw [hRveq hp,partialV_congr hRveq hp] at r₂'
  rw [hRveq hp] at r₁'
  have hrRows := hRadius u huC
  have hr₁ : |derivWithin R J V| ≤ A*W^(2*m-1) := by
    rw [r₁,← r₁']
    exact hrRows.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hr₂ : |iteratedDerivWithin 2 R J V| ≤ A*W^(2*m-2) := by
    rw [r₂,← r₂']
    exact hrRows.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hScalarSize j (hj : 1 ≤ j) (hj' : j ≤ 3) :
      |iteratedDerivWithin j P J V| ≤ A*X^(-1/2:ℝ)*W^(m-j) :=
    ((hScalar u huC).2.2.2.2 j hj hj').1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity))
  have hf₁ := hScalarSize 1 (by norm_num) (by norm_num)
  rw [iteratedDerivWithin_one,Nat.cast_one] at hf₁
  have hf₂ := hScalarSize 2 (by norm_num) (by norm_num)
  have hf₃ := hScalarSize 3 (by norm_num) (by norm_num)
  let l := (u+b)/2
  let α := -|l|^(1/(2*m))
  have hul : u < l := by dsimp [l]; linarith only [hUV]
  have hlb : l < b := by dsimp [l]; linarith only [hUV]
  have hl0 := hlb.trans hb0
  have hMono := (rrF1ChDef_powerInverseGeometry hm0).2
  have hα0 : α < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hl0.ne) _)
  have hαb : α < V := by
    change -|l|^(1/(2*m)) < -|b|^(1/(2*m))
    apply neg_lt_neg
    rw [abs_of_neg hl0,abs_of_neg hb0]
    exact Real.rpow_lt_rpow (by linarith only [hb0]) (by linarith only [hlb]) (by positivity)
  have hαu : -|u|^(1/(2*m)) ≤ α := by
    change -|u|^(1/(2*m)) ≤ -|l|^(1/(2*m))
    apply neg_le_neg
    rw [abs_of_neg hu0,abs_of_neg hl0]
    exact Real.rpow_le_rpow (by linarith only [hl0]) (by linarith only [hul]) (by positivity)
  have hPos (t : ℝ) (ht : t ∈ Icc α V) : 0 < R t := by
    have ht0 := ht.2.trans_lt hV0
    have hlo := hMono.monotoneOn hα0 ht0 ht.1
    rw [rrF1ChDef_powerInverse_left hm0 hl0] at hlo
    have hhi := hMono.monotoneOn ht0 hV0 ht.2
    rw [hInv] at hhi
    have hLower := (hGeo (u,outgoingPowerInverse m t) (hFibre _ ⟨hul.le.trans hlo,hhi⟩)).2.2.2.2.2.1
    have hGapPos : 0 < (outgoingPowerInverse m t-u)/4 := by linarith only [hlo,hul]
    exact hGapPos.trans_le hLower
  have hPlo : Real.sqrt X ≤ B*Real.sqrt (R V) := by
    have H := (hGeo p hp).2.2.2.2.2.1
    change (b-u)/4 ≤ D.radiusEps p at H
    change Y ≤ X/2 at hHalf
    rw [hGap] at H
    rw [show R V = D.radiusEps p by dsimp only [R,p]; rw [hInv],← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by linarith only [hHalf,H])
  have hPhi : Real.sqrt (R V) ≤ B*Real.sqrt X := by
    have H := (hGeo p hp).2.2.2.2.2.2.1
    change D.radiusEps p ≤ 3*(b-u)/4 at H
    rw [hGap] at H
    rw [show R V = D.radiusEps p by dsimp only [R,p]; rw [hInv]]
    exact (Real.sqrt_le_sqrt (by linarith only [H,hY,hX])).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hB1)
  have hPower : W^(2*m) = Y := by
    change (-(-Y^(1/(2*m))))^(2*m) = Y
    rw [neg_neg,← Real.rpow_mul hY.le,one_div_mul_cancel (by positivity : 2*m ≠ 0),Real.rpow_one]
  have hWX : W^(2*m) ≤ X := by
    rw [hPower]
    change Y ≤ X/2 at hHalf
    linarith only [hHalf,hX]
  have hFlux := rr64A_curveFluxOnFullFibre (m := m) hαu hαb hV0 hX (hRdiff.of_le (by norm_num))
    hPdiff hPos hA.le hB.le
  rw [hAbsW] at hFlux
  exact hFlux hPlo hPhi hWX hr₁ hr₂ hf₁
    (by simpa only [Nat.cast_ofNat] using hf₂) (by simpa only [Nat.cast_ofNat] using hf₃)

end CriticalCollapse.RrChainB
