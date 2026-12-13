module

public import CriticalCollapse.Proofs.RrChainB.CurveLapseFirstWeight
public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.Prio7.SourceFirstLapseRange
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem MiscBGB RrChainA Rij276 Ri211 GammaCe Rrx294 RiEps

/-- RR-64-A (L), first derivative on the entire matching curve.
The anomaly is the signed first derivative from the prescribed cone
and is subtracted on the upper side only. -/
theorem rr64A_sourceCurveFirstLapse {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      ∃ D : NonCollapsingSolutionData a (epsilonSeam c L eps) eps L,
        D.domain = regionK (c^2) (curveCoeffEps c L 0) uIn ∧ D.domainEps = G ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
        (∀ v, (a,v) ∈ G →
          D.radiusEps (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        let ell := logLapseError D.OmegaEpsSq ce
        let h₁ := fun v => eps*(2-eps)*
          (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let x := ce^2
          let α := x*(x+1)
          let μ := 5/2-x/2-x^2
          let w := min (D.radiusEps p*X^(x+1/2)*Y^(-x-1/2))
            (X^(3/2+(x+1)/2-α)*Y^(-1/2:ℝ))
          p ∈ G ∧
          |partialV G ell p-(if a < p.2 then h₁ p.2 else 0)| ≤ C*w ∧
          |partialV G ell p-(if a < p.2 then h₁ p.2 else 0)| ≤ C*Y^(-1:ℝ)*X^μ ∧
          |partialV G ell p| ≤ C*w+(if a < p.2 then |h₁ p.2| else 0) := by
  intro d uA
  obtain ⟨A,hA,UL,hUL,eL,heL,_,HL⟩ := Prio7.r63b4_firstLapseOnSourceRange hn hL
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hL
  obtain ⟨_,_,K,hK,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let U := min (1/2:ℝ) (min UL UR)
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let e := min eP (min eL eR)
  let B := A*(1+8*max 1 K)
  let C := B*(1+K^(1/2:ℝ))
  have hB : 0 < B := by
    dsimp only [B]
    exact mul_pos hA (by linarith only [le_max_left (1:ℝ) K])
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,U,lt_min (by norm_num) (lt_min hUL hUR),e,
    lt_min (by dsimp only [eP]; positivity) (lt_min heL heR),?_⟩
  intro c hc uIn hu eps he a G ce
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1,min_le_left U uA]
  have hu1 : -1 < uIn := by
    have h := hAbs.trans (min_le_left (1/2:ℝ) (min UL UR))
    rw [abs_of_neg hu.2] at h
    linarith only [h]
  have hua : uIn < a := ((bn01_between_iff hu.2 hu1 he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  have ha := uEps_neg he.1
  have hTailU := hAbs.trans (min_le_right (1/2:ℝ) (min UL UR))
  have hTailE := he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have huL : uIn ∈ Ico (-UL) (0:ℝ) := by
    refine ⟨?_,hu.2⟩
    have H := hTailU.trans (min_le_left UL UR)
    rw [abs_of_neg hu.2] at H
    linarith only [H]
  have heL' : eps ∈ Ioo 0 (min eL (eps1 uIn)) :=
    ⟨he.1,lt_min (hTailE.trans_le (min_le_left _ _)) (he.2.trans_le (min_le_right _ _))⟩
  have huP : uIn ∈ Ico (-(min 1 uA)) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_min_right _ ((min_le_left _ _).trans (by norm_num)))).trans hu.1,hu.2⟩
  have heP : eps ∈ Ioc 0 eP :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have he16 := heP.2.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hx0 : 0 < ce^2 := by linarith only [hPar.2.2.2.1]
  have hx1 : ce^2 ≤ 1 := hPar.2.2.2.2.1.trans hc1.le
  have hce : ce ≠ 0 := sq_pos_iff.mp hx0
  have hCurve (u : ℝ) (hu' : u ∈ Icc uIn a) :=
    (rr64A_sourceCurveCutoff hn hL).2 c hc uIn huP eps heP u hu'
  have hEnd : a < vCurveEps c L eps a := by
    have h := (hCurve a ⟨hua.le,le_rfl⟩).2
    rw [abs_of_neg ha,abs_of_neg (vCurveEps_neg c L eps a hL hce ha)] at h
    linarith only [ha,h]
  obtain ⟨D,hDB,hDE,hDC,hData,hTrace,H⟩ := HL c hc uIn huL eps heL'
  obtain ⟨Ω,r,φ,hSol,hDataR,hTraceR,HG⟩ := HR c hc uIn hu.2
    (hTailU.trans (min_le_right _ _)) eps he.1 (hTailE.trans_le (min_le_right _ _)) hua
  have hSolD : IsDoubleNullSolution 3 L G D.OmegaEpsSq D.radiusEps D.phiEps := by simpa only [hDE] using D.solutionEps
  have hCone (v : ℝ) (hv : v ∈ Icc a (vCurveEps c L eps a)) : (a,v) ∈ G :=
    ⟨hua.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hL ha hua.le hEnd hSolD hSol hData hDataR
    (fun v hv => (hTrace v (hCone v hv)).1.trans (hTraceR v (hCone v hv)).1.symm)
    (fun v hv => (hTrace v (hCone v hv)).2.trans (hTraceR v (hCone v hv)).2.symm)
    (fun v hv => (by norm_num : (0:ℝ)<1/4).trans_le (HG _ (hCone v hv)).2.2.2.1)
  refine ⟨D,hDB,hDE,hDC,hData,hTrace,?_⟩
  intro ell h₁ u hu' p X Y x α μ w
  obtain ⟨hp,hYh⟩ := hCurve u hu'
  have hu0 := hu'.2.trans_lt ha
  have hv0 := vCurveEps_neg c L eps u hL hce hu0
  have hX : 0 < X := abs_pos.mpr hu0.ne
  have hX1 : X ≤ 1 := by dsimp only [X]; rw [abs_of_neg hu0]; linarith only [hu'.1,hu1]
  let k := curveCoeffEps c L eps
  have hk : 0 < k := rrP_curveCoefficient_pos hL
  have hkK : k ≤ K := (HK c eps hc he.1.le he16).2
  have hY : Y = k*X^(x+2) := by
    dsimp only [Y,p]
    rw [abs_of_neg hv0,rrP_curveFormula hce,neg_neg]
  have hr : X/8 ≤ D.radiusEps p := by
    have hGap := (HG p hp).2.2.2.2.2.1
    have hR := (hEq p hp).2.1
    change (p.2-p.1)/4 ≤ r p at hGap
    change Y ≤ X/2 at hYh
    have hGap' : p.2-p.1 = X-Y := by
      dsimp only [p,X,Y]
      rw [abs_of_neg hu0,abs_of_neg hv0]
      ring
    rw [hGap'] at hGap
    linarith only [hR,hGap,hYh]
  have hE : |partialV G ell p-(if a < p.2 then h₁ p.2 else 0)| ≤
      A*X^((1-x)*(3+2*x)/2)*Real.sqrt (X/Y) := by
    simpa only [mul_assoc,ell,h₁,a,G,X,Y,x,p,ce] using (H p hp).2.1
  have hW := rr64A_curveFirstLapseWeight hX hX1 hk hx0.le (by norm_num) hA.le hr hY hE
  have hPower : k^x ≤ max 1 K := by
    calc
      _ ≤ (max 1 K)^x := Real.rpow_le_rpow hk.le (hkK.trans (le_max_right _ _)) hx0.le
      _ ≤ (max 1 K)^1 := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hx1
      _ = _ := Real.rpow_one _
  have hPB : A*(1+8*k^x) ≤ B := by dsimp only [B]; gcongr
  have hBC : B ≤ C := le_mul_of_one_le_right hB.le
    (by linarith only [Real.rpow_nonneg hK.le (1/2:ℝ)])
  have hr0 : 0 ≤ D.radiusEps p := (div_nonneg hX.le (by norm_num : (0:ℝ) ≤ 8)).trans hr
  have hY0 : 0 ≤ Y := abs_nonneg p.2
  have hW0 : 0 ≤ w := by
    change 0 ≤ min (D.radiusEps p*X^(x+1/2)*Y^(-x-1/2))
      (X^(3/2+(x+1)/2-α)*Y^(-1/2:ℝ))
    exact le_min (mul_nonneg (mul_nonneg hr0 (Real.rpow_nonneg hX.le _))
      (Real.rpow_nonneg hY0 _)) (mul_nonneg (Real.rpow_nonneg hX.le _)
      (Real.rpow_nonneg hY0 _))
  have hFirst : |partialV G ell p-(if a < p.2 then h₁ p.2 else 0)| ≤ C*w :=
    hW.1.trans (mul_le_mul_of_nonneg_right (hPB.trans hBC) hW0)
  have hPC : A*(1+8*k^x)*k^(1/2:ℝ) ≤ C := by
    calc
      _ ≤ B*K^(1/2:ℝ) := mul_le_mul hPB
        (Real.rpow_le_rpow hk.le hkK (by norm_num)) (by positivity) hB.le
      _ ≤ _ := by dsimp only [C]; nlinarith only [hB]
  refine ⟨hp,hFirst,?_,?_⟩
  · exact hW.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPC (by positivity)) (by positivity))
  · let q := if a < p.2 then h₁ p.2 else 0
    have hAbsQ : |q| = (if a < p.2 then |h₁ p.2| else 0) := by
      by_cases h : a < p.2 <;> simp [q,h]
    have h := abs_sub_le (partialV G ell p) q 0
    simp only [sub_zero,hAbsQ] at h
    exact h.trans (add_le_add_left hFirst _)

end CriticalCollapse.RrChainB
