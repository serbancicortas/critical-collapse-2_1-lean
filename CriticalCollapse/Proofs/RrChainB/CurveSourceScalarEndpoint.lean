module

public import CriticalCollapse.Proofs.RrChainB.CurveScalarRemainderChart
public import CriticalCollapse.Proofs.RrChainB.CurveScalarChartCombine
public import CriticalCollapse.Proofs.RrChainB.CurveSecondSource
public import CriticalCollapse.Proofs.RrChainB.CurveThirdSource
public import CriticalCollapse.Proofs.Prio7.JointRegionIRows

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem Rrx294 MiscBGB RrChainA Ri211 RiEps GammaCe

/-- RR-64-A (C1, C4), the three scalar chart sizes and remainders on
one prescribed matching curve, with the order-three half-power gain. -/
theorem rr64A_sourceCurveScalarChartRemainder {n : ℕ} {L : ℝ}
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
        D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧
        D.domainEps = G ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
        (∀ v, (a,v) ∈ G →
          D.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let V := -|p.2|^(1/(2*m))
          let J := Icc (-|u|^(1/(2*m))) V
          let F := fun t => D.phiEps (u,outgoingPowerInverse m t) -
            GarfExact.phi ce (u,outgoingPowerInverse m t)
          let W := -V
          let X := |u|
          let μ := 5/2-x/2-x^2
          Real.sqrt (D.radiusEps p)*|derivWithin F J V| ≤ C*W^(m-1)*X^μ ∧
          Real.sqrt (D.radiusEps p)*|iteratedDerivWithin 2 F J V| ≤ C*W^(m-2)*X^μ ∧
          Real.sqrt (D.radiusEps p)*|iteratedDerivWithin 3 F J V| ≤ C*W^(m-3)*X^μ ∧
          Real.sqrt (D.radiusEps p)*|iteratedDerivWithin 3 F J V| ≤
            C*W^(2*m-3)*X^(-1:ℝ)*X^(1/2:ℝ) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            let P := fun t => D.phiEps (u,outgoingPowerInverse m t)
            |iteratedDerivWithin j P J V| ≤ C*X^(-1/2:ℝ)*W^(m-j) ∧
            Real.sqrt (D.radiusEps p)*|iteratedDerivWithin j P J V| ≤ C*W^(m-j) := by
  intro d uA
  obtain ⟨_,_,A,hA,_,_,_,_,_,_,_,_,U₁,hU₁,e₁,he₁,_,H₁⟩ :=
    Prio7.r63b4_constructedFirstAndImprovedRows hn hL
  obtain ⟨B,hB,U₂,hU₂,e₂,he₂,H₂⟩ := rr64A_sourceCurveSecondRows hn hL
  obtain ⟨T,hT,U₃,hU₃,e₃,he₃,H₃⟩ := rr64A_sourceCurveThirdRows hn hL
  obtain ⟨K₀,hK₀,K₁,hK₁,HK⟩ := rrP_uniformCurveCoefficient hn hL
  let M := 1+A*(1+max 1 K₁)+B+T
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨S,hS,HC⟩ := rr64A_chartRemainderAtFibreEndpoint (N := (n:ℝ))
    (by linarith only [hnR]) hM hK₀
  let Q := Real.sqrt 8*S+5*(2*(n:ℝ))^3
  let C := max S Q
  have hC : 0 < C := hS.trans_le (le_max_left _ _)
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let e := min eP (min e₁ (min e₂ e₃))
  let U := min (1/2:ℝ) (min U₁ (min U₂ U₃))
  refine ⟨C,hC,U,lt_min (by norm_num) (lt_min hU₁ (lt_min hU₂ hU₃)),
    e,lt_min (by dsimp [eP]; positivity) (lt_min he₁ (lt_min he₂ he₃)),?_⟩
  intro c hc uIn hu eps he a G ce x m
  have hAbs : |uIn| ≤ min U uA := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hUall := hAbs
  simp only [U,le_min_iff] at hUall
  obtain ⟨⟨huHalf,hu₁,hu₂,hu₃⟩,huA⟩ := hUall
  have hEall := he.2.trans_le (min_le_left e (eps1 uIn))
  simp only [e,lt_min_iff] at hEall
  obtain ⟨heP,he₁',he₂',he₃'⟩ := hEall
  have heIn := he.2.trans_le (min_le_right _ _)
  have heP' : eps ∈ Ioc 0 eP := ⟨he.1,heP.le⟩
  have he16 := heP.le.trans (min_le_left _ _)
  have hCut {R : ℝ} (h : |uIn| ≤ R) : uIn ∈ Ico (-R) 0 := by
    rw [abs_of_neg hu.2] at h
    exact ⟨by linarith only [h],hu.2⟩
  have hCutP : uIn ∈ Ico (-(min 1 uA)) 0 := hCut (le_min (huHalf.trans (by norm_num)) huA)
  have huNeg1 : -1 < uIn := by
    rw [abs_of_neg hu.2] at huHalf
    linarith only [huHalf]
  have hIn : uIn < a := ((bn01_between_iff hu.2 huNeg1 he.1).mpr heIn).1
  have ha := uEps_neg he.1
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : (3/4:ℝ) < x := hPar.2.2.2.1
  have hx0 : 0 < x := by linarith only [hxlo]
  have hxhi : x < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hce : ce ≠ 0 := sq_pos_iff.mp hx0
  have hDen : 0 < 2*(1-x) := by linarith only [hxhi]
  have hm : 1 ≤ m := (le_div_iff₀ hDen).2 (by linarith only [hxlo])
  have hmN : m ≤ n := by
    apply (div_le_iff₀ hDen).2
    have hEq : (n:ℝ)*(2*(1-c^2)) = 1 := by rw [hc]; dsimp only [d]; field_simp; ring
    have hGap : 2*(1-c^2) ≤ 2*(1-x) := by linarith only [hPar.2.2.2.2.1]
    exact hEq.symm.trans_le (mul_le_mul_of_nonneg_left hGap (by positivity))
  obtain ⟨D,hDB,hDG,hDC,hData,hTrace,hThird⟩ :=
    H₃ c hc uIn (hCut (le_min hu₃ huA)) eps ⟨he.1,lt_min he₃' heIn⟩
  obtain ⟨D₁,_,hDG₁,_,hData₁,hTrace₁,hFirst,_,⟨hGeometry,_⟩,_⟩ :=
    H₁ c hc uIn (hCut hu₁) eps ⟨he.1,lt_min he₁' heIn⟩
  obtain ⟨D₂,_,hDG₂,_,hData₂,hTrace₂,hSecond⟩ :=
    H₂ c hc uIn (hCut (le_min hu₂ huA)) eps ⟨he.1,lt_min he₂' heIn⟩
  change D.domainEps = G at hDG
  have hSol : IsDoubleNullSolution 3 L G D.OmegaEpsSq D.radiusEps D.phiEps := hDG ▸ D.solutionEps
  have hCone v (hv : v ∈ Icc a (epsilonSeam c L eps)) : (a,v) ∈ G := ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hSame (E : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L) (hEG : E.domainEps = G)
      (hDataE : HasCenterData G (phiCenterLog ce) E.OmegaEpsSq E.radiusEps E.phiEps)
      (hTraceE : ∀ v, (a,v) ∈ G →
        E.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
        E.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) :
      EqOn E.radiusEps D.radiusEps G ∧
      EqOn (fun p => E.phiEps p-GarfExact.phi ce p) (fun p => D.phiEps p-GarfExact.phi ce p) G := by
    have hSolE : IsDoubleNullSolution 3 L G E.OmegaEpsSq E.radiusEps E.phiEps := hEG ▸ E.solutionEps
    have hEqual := r63b4_prescribedRegionI_eq hL ha hIn.le D.hab hSolE hSol hDataE hData
      (fun v hv => (hTraceE v (hCone v hv)).1.trans (hTrace v (hCone v hv)).1.symm)
      (fun v hv => (hTraceE v (hCone v hv)).2.trans (hTrace v (hCone v hv)).2.symm)
      (fun v hv => by
        change 0 < partialV G D.radiusEps (a,v)
        rw [← hDG,D.dRadius_eq hv]
        exact D.dRadius_pos v hv)
    exact ⟨fun p hp => (hEqual p hp).2.1,
      fun p hp => congrArg (fun t => t-GarfExact.phi ce p) (hEqual p hp).2.2⟩
  have hSame₁ := hSame D₁ hDG₁ hData₁ hTrace₁
  have hSame₂ := hSame D₂ hDG₂ hData₂ hTrace₂
  have hSame₂V : EqOn (partialV G (fun p => D₂.phiEps p-GarfExact.phi ce p))
      (partialV G (fun p => D.phiEps p-GarfExact.phi ce p)) G :=
    fun p hp => partialV_congr hSame₂.2 hp
  have hG0 : G ⊆ GarfExact.D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (vCurveEps_neg c L eps q.1 hL hce (hq.2.1.trans_lt ha))⟩
  have hf : ContDiffOn ℝ 3 (fun q => D.phiEps q-GarfExact.phi ce q) G :=
    hSol.2.2.2.2.1.sub (((GarfExact.garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
  refine ⟨D,hDB,hDG,hDC,hData,hTrace,?_⟩
  intro u huC p V J F W X μ
  let k := curveCoeffEps c L eps
  let Y := |p.2|
  have hu0 := huC.2.trans_lt ha
  have hpv0 : p.2 < 0 := vCurveEps_neg c L eps u hL hce hu0
  have hX0 : 0 < X := abs_pos.mpr hu0.ne
  have hY0 : 0 < Y := abs_pos.mpr hpv0.ne
  have hX1 : X ≤ 1 := by dsimp only [X]; rw [abs_of_neg hu0]; linarith only [huC.1,huNeg1]
  obtain ⟨hp,hHalf⟩ := (rr64A_sourceCurveCutoff hn hL).2 c hc uIn hCutP eps heP' u huC
  have hUV : u < p.2 := by
    change Y ≤ X/2 at hHalf
    rw [show Y = -p.2 from abs_of_neg hpv0,show X = -u from abs_of_neg hu0] at hHalf
    linarith only [hHalf,hu0]
  obtain ⟨hk₀,hk₁⟩ := HK c eps hc he.1.le he16
  have hk : 0 < k := hK₀.trans_le hk₀
  have hY : Y = k*X^(x+2) := by
    change |vCurveEps c L eps u| = _
    rw [abs_of_neg (vCurveEps_neg c L eps u hL hce hu0),rrP_curveFormula hce,neg_neg]
  have hKpow : k^x ≤ max 1 K₁ := calc
    _ ≤ (max 1 K₁)^x := Real.rpow_le_rpow hk.le (hk₁.trans (le_max_right _ _)) hx0.le
    _ ≤ (max 1 K₁)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hxhi.le
    _ = _ := Real.rpow_one _
  have hRadius : D.radiusEps p ≤ X := by
    rw [← hSame₁.1 hp]
    exact (hGeometry p hp).2.2.2.1
  have hRadius0 : 0 ≤ D.radiusEps p := by
    rw [← hSame₁.1 hp]
    exact ((div_nonneg (sub_nonneg.mpr hUV.le) (by norm_num)) : 0 ≤ (p.2-u)/4).trans
      (hGeometry p hp).1
  have hAP : 0 ≤ A*(1+max 1 K₁) := by positivity
  have hRadiusB : D.radiusEps p ≤ M*X := hRadius.trans
    (le_mul_of_one_le_left hX0.le (by dsimp [M]; linarith only [hB,hT,hAP]))
  have hF₁ := (hFirst p hp hUV).2.2.2.2.2.2
  rw [partialV_congr hSame₁.2 hp] at hF₁
  let f := fun q => D.phiEps q-GarfExact.phi ce q
  have hWeight : X*(X/Y)^x = X^(x+1)*Y^(-x) := by
    rw [Real.div_rpow hX0.le hY0.le,div_eq_mul_inv,← Real.rpow_neg hY0.le,← mul_assoc,
      show X*X^x = X^(x+1) by rw [Real.rpow_add hX0,Real.rpow_one]; ring]
  have hWeight' : X^(1-x*(x+1)) = k^x*(X^(x+1)*Y^(-x)) := by
    rw [hY,Real.mul_rpow hk.le (Real.rpow_nonneg hX0.le _),← Real.rpow_mul hX0.le]
    rw [show k^x*(X^(x+1)*(k^(-x)*X^((x+2)*(-x)))) =
      (k^x*k^(-x))*(X^(x+1)*X^((x+2)*(-x))) by ring,← Real.rpow_add hk,add_neg_cancel,
      Real.rpow_zero,one_mul,← Real.rpow_add hX0,show x+1+(x+2)*(-x)=1-x*(x+1) by ring]
  have hDelta : X^((1-x)*(3+2*x)/2) ≤ X^(1-x*(x+1)) :=
    Real.rpow_le_rpow_of_exponent_ge hX0 hX1 (by nlinarith only [hx0])
  have hf₁ : |partialV G f p| ≤ M*X^(x+1)*Y^(-x) := by
    have hEstimate := hF₁.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDelta) hA.le)
    change |partialV G f p| ≤ A*(X*(X/Y)^x+X^(1-x*(x+1))) at hEstimate
    rw [hWeight,hWeight',show X^(x+1)*Y^(-x)+k^x*(X^(x+1)*Y^(-x)) =
      (1+k^x)*(X^(x+1)*Y^(-x)) by ring] at hEstimate
    rw [mul_assoc]
    exact hEstimate.trans (by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp only [M]
      have H := mul_le_mul_of_nonneg_left (add_le_add_left hKpow 1) hA.le
      linarith only [H,hB,hT])
  obtain ⟨_,hf₂,_,_⟩ := hSecond u huC
  rw [partialV_congr hSame₂V hp,hSame₂.1 hp] at hf₂
  have hf₂' : |partialV G (partialV G f) p| ≤ M*X^(x+1)*Y^(-x-1) := by
    refine hf₂.trans ?_
    rw [show M*X^(x+1)*Y^(-x-1) = (M*X)*(X^x*Y^(-x-1)) by
      rw [Real.rpow_add hX0,Real.rpow_one]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by dsimp [M]; linarith only [hT,hAP]) hRadius hRadius0 hM) (by positivity)
  obtain ⟨_,hf₃,_,_⟩ := hThird u huC
  have hf₃' : |partialV G (partialV G (partialV G f)) p| ≤ M*X^(x+1)*Y^(-x-2) := by
    rw [mul_assoc]
    exact hf₃.trans (mul_le_mul_of_nonneg_right
      (by dsimp [M]; linarith only [hB,hAP]) (by positivity))
  have hFibre v (hv : v ∈ Icc u p.2) : (u,v) ∈ G := ⟨huC.1,huC.2,hv.1,hv.2⟩
  obtain ⟨r₁,r₂,r₃,rGain⟩ := HC hm hmN hu0 hUV hpv0 hX1 hk₀ hxlo.le hxhi.le
    hRadius0 hRadiusB hY hSol.2.1 hf hFibre hf₁ hf₂' hf₃'
  have hV0 : V < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos hY0 _)
  have hWp : 0 < W := neg_pos.mpr hV0
  have enlarge {z w : ℝ} (H : z ≤ S*w) (hw : 0 ≤ w) : z ≤ C*w :=
    H.trans (mul_le_mul_of_nonneg_right (le_max_left S Q) hw)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [mul_assoc] at r₁ ⊢
    exact enlarge r₁ (by positivity)
  · rw [mul_assoc] at r₂ ⊢
    exact enlarge r₂ (by positivity)
  · rw [mul_assoc] at r₃ ⊢
    exact enlarge r₃ (by positivity)
  · simp only [mul_assoc] at rGain ⊢
    exact enlarge rGain (by positivity)
  intro j hj hj3 P
  obtain ⟨_,hDiff,_⟩ := rr64A_physicalChartJets hUV hpv0
    (by linarith only [hm] : 0 < m) hSol.2.1 hSol.2.2.2.2.1 hFibre
  have hLow : X/8 ≤ D.radiusEps p := by
    have hGeo := (hGeometry p hp).1
    rw [hSame₁.1 hp] at hGeo
    change Y ≤ X/2 at hHalf
    have hGap : p.2-p.1 = X-Y := by
      change p.2-u = |u|-|p.2|
      rw [abs_of_neg hu0,abs_of_neg hpv0]
      ring
    rw [hGap] at hGeo
    linarith only [hGeo,hHalf]
  have hμ : 0 ≤ μ := by
    dsimp only [μ]
    nlinarith only [hx0,hxhi,mul_nonneg hx0.le (sub_nonneg.mpr hxhi.le)]
  have hcAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) (by norm_num : (0:ℝ) ≤ 1),sq_abs,one_pow]
    exact hxhi.le
  have hW : |V| = W := abs_of_neg hV0
  have hErr : Real.sqrt (D.radiusEps p)*|iteratedDerivWithin j F J V| ≤ S*W^(m-j)*X^μ := by
    interval_cases j
    · simpa only [iteratedDerivWithin_one,Nat.cast_one] using r₁
    · simpa only [Nat.cast_ofNat] using r₂
    · simpa only [Nat.cast_ofNat] using r₃
  have hErr' : Real.sqrt (D.radiusEps p) *
      |iteratedDerivWithin j (P-fun t => GarfExact.phi ce (u,outgoingPowerInverse m t)) J V| ≤
        S*|V|^(m-j)*X^μ := by
    rw [hW]
    exact hErr
  have hBounds := rr64A_scalarChartBoundsOfWeightedRemainder (A := S) (μ := μ) hcAbs hm hmN
    hUV hpv0 hX1 hS.le hμ hj hj3 hLow hRadius hDiff hErr'
  change |iteratedDerivWithin j P J V| ≤ Q*X^(-1/2:ℝ)*|V|^(m-j) ∧
    Real.sqrt (D.radiusEps p)*|iteratedDerivWithin j P J V| ≤ Q*|V|^(m-j) at hBounds
  rw [hW] at hBounds
  exact ⟨hBounds.1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right S Q) (by positivity)) (by positivity)),
    hBounds.2.trans (mul_le_mul_of_nonneg_right (le_max_right S Q) (by positivity))⟩

end CriticalCollapse.RrChainB
