module

public import CriticalCollapse.Proofs.RrChainB.CurveSourceScalarFlux
public import CriticalCollapse.Proofs.RrChainB.CurveApproximateGeometrySource
public import CriticalCollapse.Proofs.RrChainB.CurveApproximateAgreement
public import CriticalCollapse.Proofs.RrChainB.CurveLapseFirstSource
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem Rrx294 RrChainA MiscBGB Riixi300 GammaCe EpsChainB

/-- Graph node RR-64-A (A–B), RR-64A-CLOSE §§2.1–2.2. All basic
curve data, approximate-system curve estimates, and initial scalar
flux hold on the same prescribed fields. -/
theorem rr64A_sourceCurveLowRows {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ Ca > 0, ∃ Cg > 0, ∃ Cp > 0, ∃ Cf > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc uIn a ∧
        p.2 ∈ Icc (vCurve ce L p.1) (vCurve ce L a)}
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 L G Ω r φ ∧
        HasCenterData G (phiCenterLog ce) Ω r φ ∧
        (∀ v, (a,v) ∈ G →
          r (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        let θC := fun v => Real.sqrt (r (uCurve ce L v,v))*partialV G φ (uCurve ce L v,v) /
          partialV G r (uCurve ce L v,v)
        let F := phiA ce L θC (fun u => φ (u,vCurve ce L u))
        let x := ce^2
        let m := 1/(2*(1-x))
        let eₘ := m*(4*m-1)/(6*m-1)
        let V := fun u => negativePowerChart (1-x) (vCurve ce L u)
        let out := fun z =>
          let v := negativePowerChart (1-x)⁻¹ z
          let p := (uCurve ce L v,v)
          (2*m*|z|^(2*m-1))*(partialV G φ p-partialV S F p)
        (∀ z ∈ Icc (V uIn) (V a), |out z| ≤ Cf*|z|^eₘ) ∧
        (∀ u ∈ Icc uIn a, ∀ z ∈ Icc (V u) (V a),
          (∫ w in V u..z, (out w)^2) ≤ Cf*|u|^(2+(4*m-1)/(4*m^2))) ∧
        (∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let s := Real.sqrt (Y/X)
          let x := ce^2
          let α := x*(x+1)
          let g := Ω p/partialV G r p
          let Q := r p*(partialV G φ p)^2/partialV G r p
          p ∈ G ∧
          |φ p-(-ce*Real.log X-2*ce*Real.log ((1+s)/2))| ≤ Ca*X^(2-α+(x+1)/2) ∧
          |partialU G φ p-(ce/X)*(1-s)| ≤ Ca*X^(1-α+(x+1)/2) ∧
          |partialU G φ p-ce/X| ≤ Ca*X^(1-α) ∧
          |partialV G φ p-ce/(Y+Real.sqrt (X*Y))| ≤ Ca*X^(1-α) ∧
          |Q-x/Y| ≤ Ca*X^(2-α)/Y ∧
          |r p-(X-Y)/2| ≤ Ca*X^3 ∧
          |partialU G r p+1/2| ≤ Ca*X^2 ∧
          |partialV G r p-1/2| ≤ Ca*X^(2-α) ∧
          X/Ca ≤ r p ∧ r p ≤ Ca*X ∧
          |Real.log g-(Real.log 2-2*x*Real.log (4*s))| ≤ Ca*X^(2-α) ∧
          |g/((4/|L|)*X^(-α))-1| ≤ Ca*X^(2-α) ∧
          |-(derivWithin (vCurveEps c L eps) (Icc uIn a) u)*Q+(x+α)/X| ≤ Ca*X^(1-α)) ∧
        (∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let x := ce^2
          let α := alphaEps c eps
          let g := Ω p/partialV G r p
          p ∈ G ∧
          |g-gammaA ce L p| ≤ Cg*X^(2-2*α) ∧
          |g-gammaA ce L p| ≤ Cg*(X^(x+2-α)*Y^(-x)) ∧
          |partialV G r p-dvRA ce L p| ≤ Cg*X^(2-α)) ∧
        
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let α := alphaEps c eps
          p ∈ G ∧ F p = φ p ∧
          |partialV G φ p-partialV S F p| ≤ Cp*X^(2-α)*|partialV G φ p| ∧
          |partialV G φ p-partialV S F p| ≤ Cp*X^(3/2-α)*Y^(-1/2:ℝ) ∧
          |partialU G φ p-partialU S F p| ≤ Cp*X^(1-α)*Real.sqrt (Y/X) ∧
          |partialU G φ p-partialU S F p| ≤ Cp*X^(1-α) := by
  intro d uA
  obtain ⟨Ca,hCa,Ua,hUa,ea,hea,Ha⟩ := rr64A_sourceCurveBasicData hn hL
  obtain ⟨Cg,hCg,Ug,hUg,eg,heg,Hg⟩ := rr64A_sourceCurveApproximateGeometry hn hL
  obtain ⟨Cp,hCp,Up,hUp,ep,hep,Hp⟩ := rr64A_sourceCurveScalarBounds hn hL
  obtain ⟨Cf,hCf,Uf,hUf,ef,hef,Hf⟩ := rr64A_sourceCurveScalarFlux hn hL
  obtain ⟨_,_,Ul,hUl,el,hel,Hl⟩ := rr64A_sourceCurveFirstLapse hn hL
  let U := min (min (1/2:ℝ) Ul) (min Ua (min Ug (min Up Uf)))
  let e := min (min (1/16:ℝ) el) (min ea (min eg (min ep ef)))
  refine ⟨Ca,hCa,Cg,hCg,Cp,hCp,Cf,hCf,U,
    lt_min (lt_min (by norm_num) hUl) (lt_min hUa (lt_min hUg (lt_min hUp hUf))),
    e,lt_min (lt_min (by norm_num) hel) (lt_min hea (lt_min heg (lt_min hep hef))),?_⟩
  intro c hc uIn hu eps he a G ce S
  have hRest : U ≤ min Ua (min Ug (min Up Uf)) := min_le_right _ _
  have heRest : e ≤ min ea (min eg (min ep ef)) := min_le_right _ _
  have hCut {W : ℝ} (hUW : U ≤ W) : uIn ∈ Ico (-(min W uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ hUW)).trans hu.1,hu.2⟩
  have hEps {E : ℝ} (hEE : e ≤ E) : eps ∈ Ioo 0 (min E (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ hEE)⟩
  have hSmall : uIn ∈ Ioo (-1:ℝ) 0 := by
    have hLower : -(1/2:ℝ) ≤ uIn :=
      (neg_le_neg ((min_le_left U uA).trans ((min_le_left _ _).trans (min_le_left _ _)))).trans hu.1
    exact ⟨by linarith only [hLower],hu.2⟩
  have ha := uEps_neg he.1
  have hIn := ((bn01_between_iff hu.2 hSmall.1 he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  obtain ⟨Ωa,ra,φa,hSola,hDataa,hTracea,hA⟩ :=
    Ha c hc uIn (hCut (hRest.trans (min_le_left _ _))) eps (hEps (heRest.trans (min_le_left _ _)))
  have huG : U ≤ Ug := hRest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heG : e ≤ eg := heRest.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨Ωg,rg,φg,hSolg,hDatag,hTraceg,hB₁⟩ :=
    Hg c hc uIn (hCut huG) eps (hEps heG)
  have huP : U ≤ min Up Uf := hRest.trans ((min_le_right _ _).trans (min_le_right _ _))
  have heP : e ≤ min ep ef := heRest.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ωp,rp,φp,hSolp,hDatap,hTracep,_,_,hB₂⟩ :=
    Hp c hc uIn (hCut (huP.trans (min_le_left _ _))) eps (hEps (heP.trans (min_le_left _ _)))
  obtain ⟨Ω,r,φ,hSol,hData,hTrace,hB₃⟩ :=
    Hf c hc uIn (hCut (huP.trans (min_le_right _ _))) eps (hEps (heP.trans (min_le_right _ _)))
  obtain ⟨D,_,hDG,_,hDataD,hTraceD,_⟩ :=
    Hl c hc uIn (hCut ((min_le_left _ _).trans (min_le_right _ _))) eps
      (hEps ((min_le_left _ _).trans (min_le_right _ _)))
  let b := vCurveEps c L eps a
  have hEnd : a < b := D.hab
  have he16 : eps ≤ 1/16 := he.2.le.trans ((min_le_left _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have hCone w (hw : w ∈ Icc a b) : (a,w) ∈ G := ⟨hIn.le,le_rfl,hw.1,hw.2⟩
  have hSolD : IsDoubleNullSolution 3 L G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change IsDoubleNullSolution 3 L (regionIEps uIn a c L eps) D.OmegaEpsSq D.radiusEps D.phiEps
    rw [← hDG]
    exact D.solutionEps
  have hSl w (hw : w ∈ Icc a b) : 0 < partialV G D.radiusEps (a,w) := by
    change 0 < partialV (regionIEps uIn a c L eps) D.radiusEps (a,w)
    rw [← hDG,D.dRadius_eq hw]
    exact D.dRadius_pos w hw
  have hToD {O R P : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 3 L G O R P)
      (hd : HasCenterData G (phiCenterLog ce) O R P)
      (ht : ∀ v, (a,v) ∈ G → R (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hL ha hIn.le hEnd hs hSolD hd hDataD
      (fun w hw => (ht w (hCone w hw)).1.trans (hTraceD w (hCone w hw)).1.symm)
      (fun w hw => (ht w (hCone w hw)).2.trans (hTraceD w (hCone w hw)).2.symm) hSl
  have hFrom := hToD hSol hData hTrace
  have hSame {O R P : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 3 L G O R P)
      (hd : HasCenterData G (phiCenterLog ce) O R P)
      (ht : ∀ v, (a,v) ∈ G → R (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) (p : ℝ × ℝ) (hp : p ∈ G) :
      O p = Ω p ∧ R p = r p ∧ P p = φ p := by
    obtain ⟨hO,hR,hP⟩ := hToD hs hd ht p hp
    obtain ⟨hO',hR',hP'⟩ := hFrom p hp
    exact ⟨hO.trans hO'.symm,hR.trans hR'.symm,hP.trans hP'.symm⟩
  have hEqA := hSame hSola hDataa hTracea
  have hEqG := hSame hSolg hDatag hTraceg
  have hEqP := hSame hSolp hDatap hTracep
  have hRa : EqOn ra r G := fun p hp => (hEqA p hp).2.1
  have hPa : EqOn φa φ G := fun p hp => (hEqA p hp).2.2
  have hRg : EqOn rg r G := fun p hp => (hEqG p hp).2.1
  have hRp : EqOn rp r G := fun p hp => (hEqP p hp).2.1
  have hPp : EqOn φp φ G := fun p hp => (hEqP p hp).2.2
  have hcv : vCurveEps c L eps = vCurve ce L := Eps290.vCurveEps_eq_vCurve c L eps
  have hMap t (ht : t ∈ Icc uIn a) : (t,vCurve ce L t) ∈ G := by
    rw [← hcv]
    exact (hA t ht).1
  have hApprox := rr64A_approximateScalarAgreement hce hL hIn.le ha hMap hRp hPp
  refine ⟨Ω,r,φ,hSol,hData,hTrace,?_⟩
  dsimp only
  refine ⟨hB₃.1,hB₃.2,?_,?_,?_⟩
  · intro u hu
    have H := hA u hu
    have hp := H.1
    have hrV := partialV_congr hRa hp
    have hrU := partialU_congr hRa hp
    have hφV := partialV_congr hPa hp
    have hφU := partialU_congr hPa hp
    dsimp only [G,a] at hrV hrU hφV hφU
    simpa only [G,ce,a,(hEqA _ hp).1,hRa hp,hPa hp,hrV,hrU,hφV,hφU] using H
  · intro u hu
    have H := hB₁ u hu
    have hp := H.1
    have hrV := partialV_congr hRg hp
    dsimp only [G,a] at hrV
    simpa only [G,ce,a,(hEqG _ hp).1,hrV] using H
  · intro u hu
    have H := hB₂ u hu
    have hp := H.1
    have hs : (u,vCurveEps c L eps u) ∈ S := by
      rw [hcv]
      refine ⟨hu,le_rfl,?_⟩
      exact (xi_vCurve_le_iff_le_uCurve hce hL (hu.2.trans_lt ha)
        (xi_vCurve_neg_of_neg hce hL ha)).2
        (by rw [Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hL ha]; exact hu.2)
    have hφV := partialV_congr hPp hp
    have hφU := partialU_congr hPp hp
    have hAp := hApprox.1 hs
    have hAv := hApprox.2.2 hs
    have hAu := hApprox.2.1 hs
    dsimp only [G,ce,a,S] at hφV hφU hAp hAv hAu
    simpa only [G,ce,a,S,hAp,hAu,hAv,hPp hp,hφV,hφU] using H

end CriticalCollapse.RrChainB
