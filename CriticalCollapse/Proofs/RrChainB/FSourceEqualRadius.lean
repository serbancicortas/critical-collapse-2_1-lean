module

public import CriticalCollapse.Proofs.RrChainB.FSourceConeGap
public import CriticalCollapse.Proofs.RrChainB.FSourcePaired
public import CriticalCollapse.Proofs.RrChainB.I2ConstructedData

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe RiEps Ri211 Elem Rrx294

/-- RR-63-F, I-m: the source first and second radial scalar
differences imply convergence at every radius of the epsilon
initial cone, uniformly in epsilon for the fixed initial cone. -/
theorem rr63F_sourceEqualRadius {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ a ∈ Ico (-U) (0:ℝ), ∃ M > 0,
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 a)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) a →
      S.domainEps = regionIEps a (uEps eps) c L eps →
      EqOn S.radius (MiscBGB.bgSourceRadius hn hL a) S.domain →
      EqOn S.phi (fun q => (c/b0c n)*MiscBGB.bgSourceScalar hn hL a q) S.domain →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let chart := Gt36.bondiMap S.radius
      let chartE := Gt36.bondiMap S.radiusEps
      let B := chart '' S.domain
      let BE := chartE '' S.domainEps
      let f := fun q => S.phi (Function.invFunOn chart S.domain q)
      let fE := fun q => S.phiEps (Function.invFunOn chartE S.domainEps q)
      ∀ ρ : ℝ, (a,ρ) ∈ BE → (a,ρ) ∈ B ∧
        ∀ i : ℕ, i ≤ 2 →
          |((partialV BE)^[i] fE) (a,ρ)-((partialV B)^[i] f) (a,ρ)| ≤ M*eps := by
  let theta := eta/(40*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  have htSmall : theta ≤ 1/4 := ht.2.trans ((div_le_iff₀ hden).2 (by linarith only [hnR]))
  obtain ⟨U0,hU0,hU01,e0,he0,he016,H0⟩ := rr63Dc2I2_constructedSourceData hn hL ht
  obtain ⟨B0,hB0,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨P,hP,UP,hUP,eP,heP,HP⟩ := rr63F_sourceBondiDifferences hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rr63F_sourceInitialRadiusCoverage hn hL ht
  obtain ⟨_,_,UM,hUM,eM,heM,HMGeo⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨K,hK,HK⟩ := rr63F_initialConeWeights hn hL
  let U := min U0 (min UB (min UP (min UR UM)))
  let e := min e0 (min eB (min eP (min eR eM)))
  refine ⟨U,lt_min hU0 (lt_min hUB (lt_min hUP (lt_min hUR hUM))),e,lt_min he0 (lt_min heB (lt_min heP (lt_min heR heM))),?_⟩
  intro c hc a ha
  by_cases hε : 0 < eps1 a
  · have heMin : 0 < min e (eps1 a) := lt_min (by dsimp [e]; positivity) hε
    let eps0 := min e (eps1 a)/2
    have hε0 : eps0 ∈ Ioo 0 (min e (eps1 a)) := ⟨by dsimp [eps0]; positivity,by dsimp [eps0]; linarith⟩
    obtain ⟨hU0',hUB',hUP',hUR',hUM'⟩ : U ≤ U0 ∧ U ≤ UB ∧ U ≤ UP ∧ U ≤ UR ∧ U ≤ UM := by simp [U,min_le_iff]
    obtain ⟨he0',heB',heP',heR',heM'⟩ : e ≤ e0 ∧ e ≤ eB ∧ e ≤ eP ∧ e ≤ eR ∧ e ≤ eM := by simp [e,min_le_iff]
    have liftU {Z : ℝ} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
    have liftE {x Z : ℝ} (hx : x ∈ Ioo 0 (min e (eps1 a))) (h : e ≤ Z) :
        x ∈ Ioo 0 (min Z (eps1 a)) :=
      ⟨hx.1,lt_min (hx.2.trans_le ((min_le_left _ _).trans h)) (hx.2.trans_le (min_le_right _ _))⟩
    obtain ⟨S0,hdom0,hdomE0,_,hr0,hphi0,hd0,hdE0⟩ :=
      H0 c hc a (liftU hU0') eps0 (liftE hε0 he0')
    obtain ⟨_,hTop0,_,_⟩ := HR c hc a (liftU hUR') eps0 (liftE hε0 heR')
      S0 hdom0 hdomE0 hd0 hdE0
    let b := -(curveCoeffEps c L 0/4*|a|^(c^2+2))
    have hb : a < b := by
      have H := HR c hc a (liftU hUR') eps0 (liftE hε0 heR') S0 hdom0 hdomE0 hd0 hdE0
      exact H.1.trans hTop0
    have hKbase : 0 < curveCoeffEps c L 0/4 :=
      div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
    have habs : |a| ≤ U := by rw [abs_of_neg ha.2]; linarith only [ha.1]
    have ha1 : |a| ≤ 1 := habs.trans (hU0'.trans (hU01.trans (by norm_num)))
    have ha' : a ∈ Ico (-1:ℝ) 0 := liftU (hU0'.trans (hU01.trans (by norm_num)))
    have hrad0 : ContDiffOn ℝ 3 S0.radius S0.domain := S0.solution.2.2.2.1.of_le (by norm_num)
    have hf0 : ContDiffOn ℝ 3 S0.phi S0.domain := S0.solution.2.2.2.2.1
    have hV0 : ∀ q ∈ S0.domain, 0 < partialV S0.domain S0.radius q := by
      have H := Prio7.rr63B_backgroundOutgoingLower hKbase hL.le (hdom0 ▸ S0.solution) (hdom0 ▸ hd0)
      rw [← hdom0] at H
      exact fun q hq => (by norm_num : (0:ℝ) < 1/2).trans_le (H q hq)
    have hInv0 := rr63Dc2Cons_backgroundInverseC3 (show 0 ≤ c^2+2 by positivity) hKbase
      (hdom0 ▸ S0.solution.2.1) (hdom0 ▸ hrad0) (hdom0 ▸ hV0)
    rw [← hdom0] at hInv0
    have hSeg0 (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ S0.domain := by
      rw [hdom0]
      exact ⟨le_rfl,ha.2,hv.1,hv.2⟩
    let chart0 := Gt36.bondiMap S0.radius
    let D0 := chart0 '' S0.domain
    let F0 := fun q => S0.phi (Function.invFunOn chart0 S0.domain q)
    let J0 := Icc (S0.radius (a,a)) (S0.radius (a,b))
    let F := fun x => F0 (a,x)
    obtain ⟨hfJ,_,M,hM,HM⟩ := rr63F_compactRadialProfile hb S0.solution.2.1
      (hrad0.of_le (by norm_num)) hf0 hV0 hInv0.2 hSeg0
    let Vmin := K*|a|^3
    let W := max 1 (|a|/Vmin)
    let Z := max 1 Vmin⁻¹
    let μ := 1+(c^2*(c^2+1))/(2*c^2)-c^2*(c^2+1)-2*theta
    let C := B0*|a|^μ+P*Z*W^3
    have hW : 1 ≤ W := le_max_left _ _
    have hZ : 1 ≤ Z := le_max_left _ _
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨1+C+M*R+M,by positivity,?_⟩
    intro eps he S hdomB hdomE hrCanonical hphiCanonical hdB hdE chart chartE B BE f fE ρ hρ
    have hD0 : S0.domain = S.domain := hdom0.trans hdomB.symm
    have hRadius : EqOn S0.radius S.radius S0.domain :=
      hr0.trans (hD0.symm ▸ hrCanonical).symm
    have hScalar : EqOn S0.phi S.phi S0.domain :=
      hphi0.trans (hD0.symm ▸ hphiCanonical).symm
    have hEq := rr63F_fixedBackgroundProfile hRadius hScalar hInv0.1
    change D0 = (chart '' S0.domain) ∧
      EqOn F0 (fun q => S.phi (Function.invFunOn chart S0.domain q)) D0 at hEq
    rw [hD0] at hEq
    obtain ⟨hImage,hFields⟩ := hEq
    have hρE : (a,ρ) ∈ BE := hρ
    obtain ⟨hba,hbFull,hCover,hDisp⟩ :=
      HR c hc a (liftU hUR') eps (liftE he heR') S hdomB hdomE hdB hdE
    let bE := vCurveEps c L eps a
    let I := Icc a bE
    let r := fun v => S.radius (a,v)
    let rE := fun v => S.radiusEps (a,v)
    let g := fun x => f (a,x)
    let gE := fun x => fE (a,x)
    have he16 := (liftE he he0').2.le.trans ((min_le_left _ _).trans he016)
    have he1 : eps ≤ 1 := he16.trans (by norm_num)
    have hp0 : a ≤ uEps eps := ((bn01_between_iff ha.2 (by linarith only [ha.1,hU0'.trans hU01])
      he.1).mpr (he.2.trans_le (min_le_right _ _))).1.le
    have hSegE (v : ℝ) (hv : v ∈ I) : (a,v) ∈ S.domainEps := by
      rw [hdomE]
      exact ⟨le_rfl,hp0,hv.1,hv.2⟩
    have hSegB (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ S.domain := hD0 ▸ hSeg0 v hv
    have hepos : ∀ q ∈ S.domainEps, 0 < partialV S.domainEps S.radiusEps q := by
      obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
      have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
        linarith only [(rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
      exact rrF1D_epsilonOutgoing hL.le hce (uEps_neg he.1) S hdomE rfl hdE
    have hbpos : ∀ q ∈ S.domain, 0 < partialV S.domain S.radius q := by
      have H := Prio7.rr63B_backgroundOutgoingLower hKbase hL.le (hdomB ▸ S.solution) (hdomB ▸ hdB)
      rw [← hdomB] at H
      exact fun q hq => (by norm_num : (0:ℝ) < 1/2).trans_le (H q hq)
    have hrD : ContDiffOn ℝ 3 S.radius S.domain := S.solution.2.2.2.1.of_le (by norm_num)
    have hrE : ContDiffOn ℝ 3 S.radiusEps S.domainEps := S.solutionEps.2.2.2.1.of_le (by norm_num)
    have hInvB := rr63Dc2Cons_backgroundInverseC3 (show 0 ≤ c^2+2 by positivity) hKbase
      (hdomB ▸ S.solution.2.1) (hdomB ▸ hrD) (hdomB ▸ hbpos)
    rw [← hdomB] at hInvB
    have hGeo := epsilonRegion_compact_slices a (uEps eps) c L eps
    rw [← hdomE] at hGeo
    have hInvE := Gt36.gt36_compact_chart S.solutionEps.2.1 hGeo.1 hGeo.2 hrE hepos
    obtain ⟨hmB,hImB⟩ := rr63F_sourceRadialImage (hrD.of_le (by norm_num)) hSegB
      (fun v hv => hbpos _ (hSegB v hv))
    obtain ⟨_,hImE⟩ := rr63F_sourceRadialImage (hrE.of_le (by norm_num)) hSegE
      (fun v hv => hepos _ (hSegE v hv))
    have hIm : r '' Icc a b = J0 := by
      rw [hImB hb.le]
      have ea : r a = S0.radius (a,a) := (hRadius (hSeg0 a ⟨le_rfl,hb.le⟩)).symm
      have eb : r b = S0.radius (a,b) := (hRadius (hSeg0 b ⟨hb.le,le_rfl⟩)).symm
      exact congrArg₂ Icc ea eb
    have hJ : S0.radius (a,a) < S0.radius (a,b) := by
      have H := hmB ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ hb
      exact (hRadius (hSeg0 a ⟨le_rfl,hb.le⟩)).trans_lt
        (H.trans_le (hRadius (hSeg0 b ⟨hb.le,le_rfl⟩)).ge)
    have hMapB : MapsTo (fun x : ℝ => (a,x)) J0 B := by
      intro x hx
      rw [← hIm] at hx
      obtain ⟨v,hv,rfl⟩ := hx
      exact mem_image_of_mem chart (hSegB v hv)
    have hMapE : MapsTo (fun x : ℝ => (a,x)) (rE '' I) BE := by
      rintro x ⟨v,hv,rfl⟩
      exact mem_image_of_mem chartE (hSegE v hv)
    have eF : EqOn F g J0 := fun x hx => hFields (hImage.symm ▸ hMapB hx)
    have hF : ContDiffOn ℝ 3 g J0 := hfJ.congr eF.symm
    have hBound : ∀ i ≤ 3, ∀ x ∈ J0, |iteratedDerivWithin i g J0 x| ≤ M := by
      intro i hi x hx
      rw [iteratedDerivWithin_congr eF.symm hx]
      exact HM i hi x hx
    have hDerB : ∀ i ≤ 3, ∀ x ∈ J0,
        iteratedDerivWithin i g J0 x = ((partialV B)^[i] f) (a,x) :=
      P66ExtA.sourceSlice_partialV_jets
      (RiEps.bondiImage_uniqueDiffOn S.solution.2.1 (hrD.differentiableOn (by norm_num))
        (fun q hq => (hbpos q hq).ne'))
      (uniqueDiffOn_Icc hJ) hMapB
      (S.solution.2.2.2.2.1.comp hInvB.2 (surjOn_image chart S.domain).mapsTo_invFunOn)
    have hJ_E : UniqueDiffOn ℝ (rE '' I) := by
      have H := (rr63F_sourceRadialImage (hrE.of_le (by norm_num)) hSegE
        (fun v hv => hepos _ (hSegE v hv))).1 ⟨le_rfl,hba.le⟩ ⟨hba.le,le_rfl⟩ hba
      rw [hImE hba.le]
      exact uniqueDiffOn_Icc H
    have hDerE : ∀ i ≤ 3, ∀ x ∈ rE '' I,
        iteratedDerivWithin i gE (rE '' I) x = ((partialV BE)^[i] fE) (a,x) :=
      P66ExtA.sourceSlice_partialV_jets
      (RiEps.bondiImage_uniqueDiffOn S.solutionEps.2.1 (hrE.differentiableOn (by norm_num))
        (fun q hq => (hepos q hq).ne'))
      hJ_E hMapE (S.solutionEps.2.2.2.2.1.comp hInvE.2.2.2.2
        (surjOn_image chartE S.domainEps).mapsTo_invFunOn)
    have hAt (v : ℝ) (hv : v ∈ I) : r v ∈ J0 :=
      hIm ▸ mem_image_of_mem r ⟨hv.1,hv.2.trans hbFull.le⟩
    have hPair (v : ℝ) (hv : v ∈ I) (i : ℕ) (hi : i ≤ 2) :
        |iteratedDerivWithin i gE (rE '' I) (rE v)-
          (1-eps)*iteratedDerivWithin i g J0 (r v)| ≤ C*eps := by
      have hp := hSegE v hv
      have hStats := HK c hc a ha' eps ⟨he.1,he16⟩ v hv
      have hRadius := (HMGeo c hc a (liftU hUM') eps (liftE he heM') S hdomB hdomE hdB hdE (a,v) hp).2.2.2.2.2.2.2.2.2.2
      have hr₀ : 0 ≤ r v := (hdB.1 _ (hSegB v ⟨hv.1,hv.2.trans hbFull.le⟩)).1
      have hr₁ : r v ≤ 1 := hRadius.trans ha1
      have hX0 : 0 ≤ |a/v| := abs_nonneg _
      have hXmax : |a/v| ≤ W := hStats.2.2.2.2.trans (le_max_right _ _)
      have hExp0 : 0 ≤ c^2+1/2+4*theta := by positivity [ht.1]
      have hExp1 : c^2+1/2+4*theta ≤ 3 := by
        have H := (RrChainA.rrP_sourceParameterBounds hn hc).2
        linarith only [H,htSmall]
      have hXPow : |a/v|^(c^2+1/2+4*theta) ≤ W^3 := by
        refine (Real.rpow_le_rpow hX0 hXmax hExp0).trans ?_
        exact (Real.rpow_le_rpow_of_exponent_le hW hExp1).trans_eq
          (Real.rpow_natCast W 3)
      have hVrecip : |v|⁻¹ ≤ Z := by
        have H := (inv_le_inv₀ (hStats.1.trans_le hStats.2.1) (hStats.1 : 0 < Vmin)).2 hStats.2.1
        exact H.trans (le_max_right _ _)
      have hepos := he.1.le
      have hJ1 : P*(eps*r v*|a/v|^(c^2+1/2+4*theta)) ≤ C*eps := by
        calc
          _ ≤ P*(eps*1*W^3) := by gcongr
          _ ≤ P*(eps*Z*W^3) := by gcongr
          _ = P*Z*W^3*eps := by ring
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_right
              (show P*Z*W^3 ≤ C from le_add_of_nonneg_left (by positivity)) hepos
      have hJ2 : P*(eps*r v*|v|⁻¹*|a/v|^(c^2+1/2+4*theta)) ≤ C*eps := by
        calc
          _ ≤ P*(eps*1*Z*W^3) := by gcongr
          _ = P*Z*W^3*eps := by ring
          _ ≤ _ := by
            exact mul_le_mul_of_nonneg_right
              (show P*Z*W^3 ≤ C from le_add_of_nonneg_left (by positivity)) hepos
      rw [hDerE i (hi.trans (by omega)) _ (mem_image_of_mem rE hv),
        hDerB i (hi.trans (by omega)) _ (hAt v hv)]
      interval_cases i
      · simp only [Function.iterate_zero,id_eq]
        change |fE (chartE (a,v))-(1-eps)*f (chart (a,v))| ≤ _
        dsimp only [fE,f]
        rw [hInvE.1.injOn.leftInvOn_invFunOn hp,
          hInvB.1.leftInvOn_invFunOn (hSegB v ⟨hv.1,hv.2.trans hbFull.le⟩)]
        have H := (HB c hc a (liftU hUB') eps (liftE he heB') S hdomB hdomE hdB hdE (a,v) hp).1
        have H' : |S.phiEps (a,v)-(1-eps)*S.phi (a,v)| ≤ B0*eps*r v*|a|^μ := H
        calc
          _ ≤ B0*eps*r v*|a|^μ := H'
          _ ≤ B0*eps*1*|a|^μ := by gcongr
          _ = B0*|a|^μ*eps := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hepos
      · have H := (HP c hc a (liftU hUP') eps (liftE he heP') S hdomB hdomE hdB hdE (a,v) hp).2.2.2.1
          1 (by omega) (by omega)
        change |partialV BE fE (chartE (a,v))-(1-eps)*partialV B f (chart (a,v))| ≤ _
        exact (by
          simpa only [Function.iterate_one,Nat.cast_one,sub_self,Real.rpow_zero,mul_one] using H :
          |_ - _| ≤ P*(eps*r v*|a/v|^(c^2+1/2+4*theta))).trans hJ1
      · have H := (HP c hc a (liftU hUP') eps (liftE he heP') S hdomB hdomE hdB hdE (a,v) hp).2.2.2.1
          2 (by omega) (by omega)
        change |partialV BE (partialV BE fE) (chartE (a,v))-
          (1-eps)*partialV B (partialV B f) (chart (a,v))| ≤ _
        exact (by
          simpa only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,Nat.cast_ofNat,
            show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one] using H :
          |_ - _| ≤ P*(eps*r v*|v|⁻¹*|a/v|^(c^2+1/2+4*theta))).trans hJ2
    obtain ⟨q,hq,hqEq⟩ := hρE
    have hqa : q.1 = a := congrArg Prod.fst hqEq
    have hv : q.2 ∈ I := by
      have hqR : q ∈ regionIEps a (uEps eps) c L eps := hdomE ▸ hq
      obtain ⟨hq1,hq2⟩ := hqR.2.2
      rw [hqa] at hq1 hq2
      exact ⟨hq1,hq2⟩
    have hρr : rE q.2 = ρ := by
      change S.radiusEps (a,q.2) = ρ
      rw [← hqa,Prod.mk.eta]
      exact congrArg Prod.snd hqEq
    have hρI : ρ ∈ rE '' I := ⟨q.2,hv,hρr⟩
    have hCov : rE '' I ⊆ J0 := hIm ▸ hCover
    refine ⟨hMapB (hCov hρI),?_⟩
    intro i hi
    rw [← hDerB i (hi.trans (by omega)) _ (hCov hρI),
      ← hDerE i (hi.trans (by omega)) _ hρI]
    have hFinal := rr63F_equalRadiusFromProfiles hJ hF hM hBound ⟨he.1.le,he1⟩
      hCov hAt hDisp hPair ρ hρI i hi
    exact hFinal.trans (mul_le_mul_of_nonneg_right (by linarith) he.1.le)
  · refine ⟨1,one_pos,?_⟩
    intro eps he
    exact False.elim (hε (he.1.trans (he.2.trans_le (min_le_right _ _))))

end CriticalCollapse.RrChainB
