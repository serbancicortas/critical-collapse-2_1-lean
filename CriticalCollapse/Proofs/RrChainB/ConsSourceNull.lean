module

public import CriticalCollapse.Proofs.RrChainB.ConsMixedMajorants
public import CriticalCollapse.Proofs.RrChainB.ConsBondiPullback
public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric
public import CriticalCollapse.Proofs.Prio7.NormalizedBackground

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- RR-63-DC2-CONS §4.2: I-l on the two actual Bondi images.
The improved mixed scalar estimate uses the original I2 absorption. -/
theorem rr63Dc2Cons_sourceRadialNull {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radius
      let chartE := Gt36.bondiMap S.radiusEps
      let B := chart '' S.domain
      let BE := chartE '' D
      let inv := Function.invFunOn chart S.domain
      let invE := Function.invFunOn chartE D
      let ph := fun q => S.phi (inv q)
      let phe := fun q => S.phiEps (invE q)
      let gb := fun q => -2*partialU S.domain S.radius (inv q)
      let gbe := fun q => -2*partialU D S.radiusEps (invE q)
      let N := fun q => BondiConv2.bondiN B (gb q) ph q
      let NE := fun q => BondiConv2.bondiN BE (gbe q) phe q
      ∀ p ∈ D,
        |partialV BE NE (chartE p)-(1-eps)*partialV B N (chart p)| ≤
          C*eps*|p.1/p.2|^(c^2+1/2+4*theta) := by
  intro theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one hden).2 (by linarith only [hnR]))
  have hInv := (one_le_inv₀ ht0).mpr ht1
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨G,hG,UG,hUG,_,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨UI,hUI,eI,heI,I,hI,TI,hTI,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let s₀ := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hs₀ : 0 ≤ s₀ := div_nonneg (by linarith only [hnR]) (by positivity)
  have hs₀1 : s₀ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hpow : 0 < 2-s₀*(s₀+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hs₀1) (show 0 < s₀+2 by positivity)]
  obtain ⟨UT,hUT,HT⟩ := LocRi191.improveA3_small_rpow TI _ hTI.le hpow
  let U := min UK (min UM (min UA (min UG (min UI (min UO UT)))))
  let eP4 := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eK (min eM (min eI (min (1/16:ℝ) eP4)))
  let F := A+K+I
  let C := (4*F+16*F^2)*theta⁻¹
  have hA0 := zero_le_one.trans hA
  have hF : 0 < F := by dsimp [F]; positivity
  have hAF : A ≤ F := by dsimp [F]; linarith only [hK,hI]
  have hKF : K ≤ F := by dsimp [F]; linarith only [hA0,hI]
  have hIF : I ≤ F := by dsimp [F]; linarith only [hA0,hK]
  refine ⟨C,by dsimp [C]; positivity,U,
    lt_min hUK (lt_min hUM (lt_min hUA (lt_min hUG (lt_min hUI (lt_min hUO.1 hUT))))),
    e,lt_min heK (lt_min heM (lt_min heI (lt_min (by norm_num) (by dsimp [eP4]; positivity)))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D chart chartE BD BE inv invE ph phe gb gbe N NE p hp
  obtain ⟨hUK',hUM',hUA',hUG',hUI',hUO',hUT'⟩ :
      U ≤ UK ∧ U ≤ UM ∧ U ≤ UA ∧ U ≤ UG ∧ U ≤ UI ∧ U ≤ UO ∧ U ≤ UT := by simp [U,min_le_iff]
  obtain ⟨heK',heM',heI',he16',heP4'⟩ :
      e ≤ eK ∧ e ≤ eM ∧ e ≤ eI ∧ e ≤ 1/16 ∧ e ≤ eP4 := by simp [e,min_le_iff]
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hUA'.trans hUA1]
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*TI) := by
    have H := HT |uIn| ⟨abs_nonneg _,huAbs.trans hUT'⟩
    rw [hc]
    apply (le_div_iff₀ (show 0 < 2*TI by positivity)).2
    nlinarith only [H]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP4'))
  have hcl : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hdomE]
    exact (HO c hc uIn (liftU hUO') eps (liftE he16')).2.2
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hBg := HA U e hUA' he16' heP4' c hc uIn hu eps he S hdomB hdomE hdB
  have hMe := HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hup := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvp := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps _ hL hce hup)
  let V := |p.2|
  let X := |p.1/p.2|
  let h := X^(-1/2:ℝ)
  let s := X^(c^2)
  let Q := X^theta
  let j := theta⁻¹
  have hV : 0 < V := abs_pos.mpr hvp.ne
  have hX : 1 ≤ X := by
    dsimp [X]
    rw [abs_div,le_div_iff₀ hV,one_mul,abs_of_neg hup]
    dsimp only [V]
    rw [abs_of_neg hvp]
    exact neg_le_neg hpR.2.2.1
  have hX0 := zero_lt_one.trans_le hX
  have hh : 0 < h := Real.rpow_pos_of_pos hX0 _
  have hh2 : X*h^2 = 1 := by
    dsimp [h]
    rw [← Real.rpow_two,← Real.rpow_mul hX0.le,show (-1/2:ℝ)*2 = -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ hX0.ne']
  have hXu : X*V = |p.1| := by dsimp only [X,V]; rw [abs_div,div_mul_cancel₀ _ hV.ne']
  obtain ⟨hBu,hBv,_,_,hr,hrU,hP,hP',hU,hU',_,_,_⟩ := hBg p hp
  have hru : |partialU D S.radius p| ≤ 1 := by
    rw [abs_of_nonpos (by linarith only [hU])]
    linarith only [hU']
  have hrv : |partialV D S.radius p| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hP])]
    linarith only [hP']
  have hFv : |partialV D S.phi p| ≤ F/V*h := by
    rw [(Prio7.rr63Dc2_similarityWeightIdentities (s := c^2) hup.ne hvp.ne).1] at hBv
    calc _ ≤ A*(V⁻¹*h) := hBv
         _ ≤ F*(V⁻¹*h) := by gcongr
         _ = _ := by ring
  have hFu : |partialU D S.phi p| ≤ F/V*h := by
    have heq : A/|p.1| = A/V*X^(-1:ℝ) := by
      rw [← hXu,Real.rpow_neg_one]; ring
    rw [heq] at hBu
    exact hBu.trans (by
      apply mul_le_mul (div_le_div_of_nonneg_right hAF hV.le)
      · exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      · positivity
      · positivity)
  have hMixed := rr63Dc2Cons_weightedBackgroundMixed hsB hp hr
    (show 0 ≤ F/V*h by positivity) hru hrv hFu hFv
  let f := scalarDifference S.phi S.phiEps eps
  let dr := radiusDifference S.radius S.radiusEps
  have hi₀ := (HI c hc uIn (liftU hUI') hsmall eps (liftE heI') S hdomB hdomE hdB hdE p hp).2.2.2.2
  have hd₀ := (HK c hc uIn (liftU hUK') eps (liftE heK') S hdomB hdomE hdB hdE p hp).2.2.1
  have hi' : |partialU D (partialV D f) p| ≤ F*eps*j*S.radius p/V*s*h*Q := by
    have he0 := he.1.le
    change |partialU D (partialV D f) p| ≤ I*eps*j*S.radius p*
      (|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) at hi₀
    have id := (Prio7.rr63Dc2_similarityWeightIdentities (s := c^2-1/2+theta) hup.ne hvp.ne).2.2.2
    rw [show -c^2-1/2-theta = -(c^2-1/2+theta)-1 by ring,id,
      Real.rpow_add hX0,Real.rpow_sub hX0] at hi₀
    have hHalf : (X^(1/2:ℝ))⁻¹ = h := by
      dsimp only [h]
      rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv,hHalf] at hi₀
    calc _ ≤ F*eps*j*S.radius p*(V⁻¹*(s*h*Q)) := hi₀.trans (by gcongr)
         _ = _ := by ring
  have hd' : |partialV D dr p| ≤ F*eps*(S.radius p)^2*s*Q := by
    have he0 := he.1.le
    change |partialV D dr p| ≤ K*eps*(S.radius p)^2*X^(c^2+theta) at hd₀
    rw [Real.rpow_add hX0] at hd₀
    calc _ ≤ F*eps*(S.radius p)^2*(s*Q) := hd₀.trans (by gcongr)
         _ = _ := by ring
  have hRE : ∀ q ∈ D, 0 < partialV D S.radiusEps q := fun q hq => by
    have H := (hMe q hq).2.2.1.1
    linarith only [H]
  have hRB : ∀ q ∈ S.domain, 0 < partialV S.domain S.radius q := by
    obtain ⟨_,hGpos,_⟩ := HG c uIn hc hu.2 (huAbs.trans hUG') S.OmegaSq S.radius S.phi
      (hdomB ▸ S.solution) (hdomB ▸ hdB)
    rw [← hdomB] at hGpos
    intro q hq
    by_contra! hbad
    exact (div_nonpos_of_nonneg_of_nonpos (S.solution.2.2.2.2.2.1 q hq).le hbad).not_gt
      (hGpos q hq)
  have hrB : ContDiffOn ℝ 3 S.radius S.domain := S.solution.2.2.2.1.of_le (by norm_num)
  have hfB : ContDiffOn ℝ 2 S.phi S.domain := S.solution.2.2.2.2.1.of_le (by norm_num)
  have hrE : ContDiffOn ℝ 3 S.radiusEps D := hsE.2.2.2.1.of_le (by norm_num)
  have hfE : ContDiffOn ℝ 2 S.phiEps D := hsE.2.2.2.2.1.of_le (by norm_num)
  have hInvB := rr63Dc2Cons_backgroundInverseC3 (show 0 ≤ c^2+2 by positivity)
    (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num))
    (hdomB ▸ S.solution.2.1) (hdomB ▸ hrB) (hdomB ▸ hRB)
  rw [← hdomB] at hInvB
  have hGeo := epsilonRegion_compact_slices uIn (uEps eps) c L eps
  rw [← hdomE] at hGeo
  have hIE := Gt36.gt36_compact_chart hsE.2.1 hGeo.1 hGeo.2 hrE hRE
  have eB := rr63Dc2Cons_nullPullback S.solution.2.1 (hrB.of_le (by norm_num)) hfB
    hRB hInvB.1 (hInvB.2.of_le (by norm_num)) (hsub hp)
  have eE := rr63Dc2Cons_nullPullback hsE.2.1 (hrE.of_le (by norm_num)) hfE
    hRE hIE.1.injOn (hIE.2.2.2.2.of_le (by norm_num)) hp
  have e₁ : EqOn (partialU D S.phi) (partialU S.domain S.phi) D :=
    fun q hq => Model2.partialU_subset hsub hsE.2.1 hq
      (hfB.differentiableOn (by norm_num) q (hsub hq))
  have e₂ : partialV D (partialU D S.phi) p = partialV S.domain (partialU S.domain S.phi) p :=
    (partialV_congr e₁ hp).trans (Model2.partialV_subset hsub hsE.2.1 hp
      ((contDiffOn_partialU (n := 1) hfB S.solution.2.1).differentiableOn (by norm_num) p (hsub hp)))
  have eR : partialV D S.radius p = partialV S.domain S.radius p :=
    Model2.partialV_subset hsub hsE.2.1 hp (hrB.differentiableOn (by norm_num) p (hsub hp))
  change partialV BD N (chart p) = _ at eB
  change partialV BE NE (chartE p) = _ at eE
  rw [eB,eE,← e₂,← eR,Calc.partialV_partialU_comm hsE.2.1 hcl (hfB.mono hsub) hp,
    Calc.partialV_partialU_comm hsE.2.1 hcl hfE hp]
  have hP0 := (by norm_num : (1/4:ℝ) ≤ 1/2).trans hP
  have hPE := (hMe p hp).2.2.1.1
  have hb := rr63Dc2Cons_radialNullBound S.radius S.radiusEps S.phi S.phiEps (1-eps) p hP0 hPE
  have hreg := hfB.mono hsub
  have Hjet : EqOn (partialV D f)
      (fun q => partialV D S.phiEps q-(1-eps)*partialV D S.phi q) D := by
    intro q hq
    unfold f scalarDifference
    rw [partialV_sub (hsE.2.1 q hq) (hfE.differentiableOn (by norm_num) q hq)
      ((hreg.differentiableOn (by norm_num) q hq).const_mul _),
      GT03.partialV_const_mul _ (hsE.2.1 q hq) (hreg.differentiableOn (by norm_num) q hq)]
  have Hjet' : partialU D (partialV D f) p =
      partialU D (partialV D S.phiEps) p-(1-eps)*partialU D (partialV D S.phi) p := by
    have dB := differentiableWithinAt_partialV hreg hsE.2.1 hp
    rw [partialU_congr Hjet hp,partialU_sub (hsE.2.1 p hp)
      (differentiableWithinAt_partialV hfE hsE.2.1 hp) (dB.const_mul _),
      GT03.partialU_const_mul _ (hsE.2.1 p hp) dB]
  have eDr : partialV D dr p = partialV D S.radiusEps p-partialV D S.radius p :=
    partialV_sub (hsE.2.1 p hp) (hrE.differentiableOn (by norm_num) p hp)
      ((hrB.mono hsub).differentiableOn (by norm_num) p hp)
  rw [← Hjet',← eDr] at hb
  have hFac := mul_le_of_le_one_left (abs_nonneg (partialU D (partialV D S.phi) p))
    (show 1-eps ≤ 1 by linarith only [he.1])
  have hProd : |((1-eps)*partialU D (partialV D S.phi) p)*partialV D dr p| ≤
      F^2*eps*S.radius p/V*s*h*Q := by
    have he0 := he.1.le
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    calc
      _ ≤ |partialU D (partialV D S.phi) p| *(F*eps*(S.radius p)^2*s*Q) := by gcongr
      _ = (S.radius p*|partialU D (partialV D S.phi) p|)*(F*eps*S.radius p*s*Q) := by ring
      _ ≤ (F/V*h)*(F*eps*S.radius p*s*Q) := by gcongr
      _ = _ := by ring
  have hrV : S.radius p/V ≤ X := by
    exact (div_le_iff₀ hV).2 (hXu.symm ▸ hrU)
  have Hb := rr63Dc2Cons_radialNullMajorants hr hV hh hh2 (Real.rpow_nonneg hX0.le _)
    (Real.rpow_nonneg hX0.le _) hInv he.1.le hF.le hrV hi' hProd
  have eAbs : |((1-eps)*partialU D (partialV D S.phi) p)*partialV D dr p| =
      |(1-eps)*partialU D (partialV D S.phi) p| *|partialV D dr p| := abs_mul _ _
  rw [mul_assoc 16,← eAbs] at hb
  refine (hb.trans Hb).trans ?_
  have hhinv : h⁻¹ = X^(1/2:ℝ) := by
    rw [show h = X^(-(1/2):ℝ) by dsimp [h]; congr 1; ring,Real.rpow_neg hX0.le,inv_inv]
  rw [div_eq_mul_inv,hhinv]
  have hexp : s*Q*X^(1/2:ℝ) ≤ X^(c^2+1/2+4*theta) := by
    dsimp [s,Q]
    rw [← Real.rpow_add hX0,← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [ht0])
  calc
    _ = C*eps*(s*Q*X^(1/2:ℝ)) := by dsimp [C,j]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (show 0 ≤ C*eps by
      exact mul_nonneg (by dsimp [C]; positivity) he.1.le)

end CriticalCollapse.RrChainB
