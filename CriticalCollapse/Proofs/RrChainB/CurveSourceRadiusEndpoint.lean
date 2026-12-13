module

public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets
public import CriticalCollapse.Proofs.RrChainB.CurveRadiusChartWeights
public import CriticalCollapse.Proofs.RrChainB.CurveBasicData
public import CriticalCollapse.Proofs.Prio7.ConstructedThirdRadius

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem Rrx294 MiscBGB RrChainA Ri211 RiEps DoubleNull GammaCe

/-- RR-64-A (C2), RR-64A-CLOSE §2.3, on the prescribed common
Region I solution. The chart radius derivatives satisfy all three
bounds and the relative first-derivative comparison. -/
theorem rr64A_sourceCurveRadiusChart {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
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
        D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧
        D.domainEps = G ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
        (∀ v, (a,v) ∈ G →
          D.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        ∀ u ∈ Icc uIn a,
          let V := -|vCurveEps c L eps u|^(1/(2*m))
          let J := Icc (-|u|^(1/(2*m))) V
          let R := fun W => D.radiusEps (u,outgoingPowerInverse m W)
          let W := -V
          let X := |u|
          |derivWithin R J V| ≤ C*W^(2*m-1) ∧
          |iteratedDerivWithin 2 R J V| ≤ C*W^(2*m-2) ∧
          |iteratedDerivWithin 3 R J V| ≤ C*W^(2*m-3) ∧
          |derivWithin R J V-m*W^(2*m-1)| ≤ C*W^(2*m-1)*X^(2-x*(x+1)) := by
  intro d uA
  obtain ⟨A,hA,UA,hUA,eA,heA,HA⟩ := rr64A_sourceCurveBasicData hn hL
  obtain ⟨_,_,_,_,_,_,B,hB,_,_,_,_,UB,hUB,eB,heB,_,HB⟩ :=
    Prio7.r63b4_constructedFirstAndImprovedRows hn hL
  obtain ⟨T,hT,_,_,_,_,_,_,UT,hUT,eT,heT,_,HT⟩ := Prio7.r63b4_constructedThirdRadiusAndForcing hn hL
  obtain ⟨K₀,hK₀,_,_,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let U := min (1/2:ℝ) (min UA (min UB UT))
  let e := min eP (min eA (min eB eT))
  let M := 1+A+B+T
  let N := 2*(n:ℝ)
  let Q := M*(1+K₀⁻¹)
  let C := 1+N*Q+2*N^2*Q+5*N^3*Q
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hC : 0 < C := by dsimp [C,N,Q]; positivity
  refine ⟨C,hC,U,lt_min (by norm_num) (lt_min hUA (lt_min hUB hUT)),
    e,lt_min (by dsimp [eP]; positivity) (lt_min heA (lt_min heB heT)),?_⟩
  intro c hc uIn hu eps he a G ce x m
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1,min_le_left U uA]
  have hUBounds := huAbs
  simp only [U,le_min_iff] at hUBounds
  obtain ⟨huHalf,huA,huB,huT⟩ := hUBounds
  have hEps := he.2.trans_le (min_le_left e (eps1 uIn))
  simp only [e,lt_min_iff] at hEps
  obtain ⟨heP,heA',heB',heT'⟩ := hEps
  have heIn := he.2.trans_le (min_le_right e (eps1 uIn))
  have heP' : eps ∈ Ioc 0 eP := ⟨he.1,heP.le⟩
  have he16 := heP.le.trans (min_le_left _ _)
  have hCut {W : ℝ} (h : |uIn| ≤ W) : uIn ∈ Ico (-W) 0 := by
    rw [abs_of_neg hu.2] at h
    exact ⟨by linarith only [h],hu.2⟩
  have hAbsA : |uIn| ≤ uA := by rw [abs_of_neg hu.2]; linarith only [hu.1,min_le_right U uA]
  have hCutA' : uIn ∈ Ico (-(min UA uA)) 0 := hCut (le_min huA hAbsA)
  have hCutP : uIn ∈ Ico (-(min 1 uA)) 0 :=
    hCut (le_min (huHalf.trans (by norm_num)) hAbsA)
  have hu1 : -1 < uIn := by
    rw [abs_of_neg hu.2] at huHalf
    linarith only [huHalf]
  have hIn : uIn < a := ((bn01_between_iff hu.2 hu1 he.1).mpr heIn).1
  have ha := uEps_neg he.1
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hXlow : (3/4:ℝ) < x := hPar.2.2.2.1
  have hx : 0 < x := by linarith only [hXlow]
  have hx1 : x < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hce : ce ≠ 0 := sq_pos_iff.mp hx
  have hDen : 0 < 2*(1-x) := by linarith only [hx1]
  have hm : 1 ≤ m := (le_div_iff₀ hDen).2 (by linarith only [hXlow])
  have hmN : m ≤ n := by
    apply (div_le_iff₀ hDen).2
    have hEq : (n:ℝ)*(2*(1-c^2)) = 1 := by rw [hc]; dsimp only [d]; field_simp; ring
    have hGap : 2*(1-c^2) ≤ 2*(1-x) := by linarith only [hPar.2.2.2.2.1]
    calc
      (1:ℝ) = (n:ℝ)*(2*(1-c^2)) := hEq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hGap hn0.le
  have hEnd : a < epsilonSeam c L eps := by
    have hSize := ((rr64A_sourceCurveCutoff hn hL).2 c hc uIn hCutP eps heP' a
      ⟨hIn.le,le_rfl⟩).2
    have hb : vCurveEps c L eps a < 0 := vCurveEps_neg c L eps a hL hce ha
    rw [abs_of_neg hb,abs_of_neg ha] at hSize
    change a < vCurveEps c L eps a
    linarith only [hSize,ha]
  obtain ⟨D,hDB,hDG,hDC,hData,hTrace,hThird,_⟩ :=
    HT c hc uIn (hCut huT) eps ⟨he.1,lt_min heT' heIn⟩
  obtain ⟨D₂,_,hDG₂,_,hData₂,hTrace₂,_,hSecond,⟨hGeo,_⟩,_⟩ :=
    HB c hc uIn (hCut huB) eps ⟨he.1,lt_min heB' heIn⟩
  obtain ⟨Ω,r,φ,hSolA,hDataA,hTraceA,hBasic⟩ :=
    HA c hc uIn hCutA' eps ⟨he.1,lt_min heA' heIn⟩
  change D.domainEps = G at hDG
  change D₂.domainEps = G at hDG₂
  have hSol : IsDoubleNullSolution 3 L G D.OmegaEpsSq D.radiusEps D.phiEps :=
    hDG ▸ D.solutionEps
  have hSol₂ : IsDoubleNullSolution 3 L G D₂.OmegaEpsSq D₂.radiusEps D₂.phiEps :=
    hDG₂ ▸ D₂.solutionEps
  have hEdge v (hv : v ∈ Icc a (epsilonSeam c L eps)) : (a,v) ∈ G :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hSlope v (hv : v ∈ Icc a (epsilonSeam c L eps)) : 0 < partialV G D.radiusEps (a,v) := by
    rw [← hDG,D.dRadius_eq hv]
    exact D.dRadius_pos v hv
  have hSameA := r63b4_prescribedRegionI_eq hL ha hIn.le hEnd hSolA hSol hDataA hData
    (fun v hv => (hTraceA v (hEdge v hv)).1.trans (hTrace v (hEdge v hv)).1.symm)
    (fun v hv => (hTraceA v (hEdge v hv)).2.trans (hTrace v (hEdge v hv)).2.symm) hSlope
  have hSame₂ := r63b4_prescribedRegionI_eq hL ha hIn.le hEnd hSol₂ hSol hData₂ hData
    (fun v hv => (hTrace₂ v (hEdge v hv)).1.trans (hTrace v (hEdge v hv)).1.symm)
    (fun v hv => (hTrace₂ v (hEdge v hv)).2.trans (hTrace v (hEdge v hv)).2.symm) hSlope
  have hEqA : EqOn r D.radiusEps G := fun p hp => (hSameA p hp).2.1
  have hEq₂ : EqOn D₂.radiusEps D.radiusEps G := fun p hp => (hSame₂ p hp).2.1
  have hEq₂V : EqOn (partialV G D₂.radiusEps) (partialV G D.radiusEps) G :=
    fun p hp => partialV_congr hEq₂ hp
  refine ⟨D,hDB,hDG,hDC,hData,hTrace,?_⟩
  intro u hu' V J R W X
  let v := vCurveEps c L eps u
  let p := (u,v)
  let Y := |v|
  let k := curveCoeffEps c L eps
  have hu0 := hu'.2.trans_lt ha
  have hv0 := vCurveEps_neg c L eps u hL hce hu0
  have hX : 0 < X := abs_pos.mpr hu0.ne
  have hY : 0 < Y := abs_pos.mpr hv0.ne
  obtain ⟨hp,hYHalf⟩ := (rr64A_sourceCurveCutoff hn hL).2 c hc uIn hCutP eps heP' u hu'
  have hX1 : X ≤ 1 := by
    dsimp only [X]
    rw [abs_of_neg hu0]
    linarith only [hu'.1,hu1]
  have hY1 : Y ≤ 1 := by change Y ≤ X/2 at hYHalf; linarith only [hYHalf,hX1]
  have hW : 0 < W := by
    change 0 < -(-Y^(1/(2*m)))
    rw [neg_neg]
    exact Real.rpow_pos_of_pos hY _
  have hCurve : Y = k*X^(x+2) := by
    dsimp only [Y,v]
    rw [abs_of_neg hv0,rrP_curveFormula hce,neg_neg]
  have hChart : Y = W^(2*m) := by
    change Y = (-(-Y^(1/(2*m))))^(2*m)
    rw [neg_neg,← Real.rpow_mul hY.le,one_div_mul_cancel (by linarith only [hm] : 2*m ≠ 0),
      Real.rpow_one]
  have hCoeff : K₀ ≤ k := (HK c eps hc he.1.le he16).1
  have hRadius : D.radiusEps p ≤ X := by
    rw [← hEq₂ hp]
    exact (hGeo p hp).2.2.2.1
  have hRel : |partialV G D.radiusEps p-1/2| ≤ A*X^(2-x*(x+1)) := by
    rw [← partialV_congr hEqA hp]
    exact (hBasic u hu').2.2.2.2.2.2.2.2.1
  have hAlpha : 0 ≤ 2-x*(x+1) := by
    have hMul : x*(x+1) ≤ (1:ℝ)*2 :=
      mul_le_mul hx1.le (by linarith only [hx1]) (by positivity) zero_le_one
    linarith only [hMul]
  have hFirst : |partialV G D.radiusEps p| ≤ M := by
    have ht := abs_sub_le (partialV G D.radiusEps p) (1/2) 0
    simp only [sub_zero,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    have hRel' := hRel.trans (mul_le_of_le_one_right hA.le (Real.rpow_le_one hX.le hX1 hAlpha))
    exact ht.trans (by dsimp only [M]; linarith only [hRel',hB,hT])
  have hRel' : |partialV G D.radiusEps p-1/2| ≤ M*X^(2-x*(x+1)) :=
    hRel.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith only [hB,hT]) (by positivity))
  have hTwo : |partialV G (partialV G D.radiusEps) p| ≤ M*D.radiusEps p*(X/Y)^(x+1) := by
    have h2 := (hSecond p hp).2.2.2.2.2.2.2.1
    rw [partialV_congr hEq₂V hp,hEq₂ hp] at h2
    have hr0 : 0 ≤ D.radiusEps p := by
      have hLower := (hGeo p hp).1
      rw [hEq₂ hp] at hLower
      exact (div_nonneg (sub_nonneg.mpr hp.2.2.1) (by norm_num)).trans hLower
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith only [hA,hT]) hr0) (by positivity))
  have hThree : |partialV G (partialV G (partialV G D.radiusEps)) p| ≤ M*(X/Y)^(x+2) :=
    (hThird p hp).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith only [hA,hB]) (by positivity))
  have hJ := rr64A_curveEndpointChartJets hn hL hc hCutP heP' hu'
    (by linarith only [hm] : 0 < m) hSol.2.1
    (hSol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 D.radiusEps G)
  obtain ⟨_,hj₁,hj₂,hj₃⟩ := hJ
  dsimp only [R,J,V]
  rw [hj₁,hj₂,hj₃]
  exact rr64A_curveRadiusChartWeights hm hmN hM hK₀ hX hY hY1 hW hCoeff hx.le hx1.le
    hRadius hCurve hChart hFirst hRel' hTwo hThree

end CriticalCollapse.RrChainB
