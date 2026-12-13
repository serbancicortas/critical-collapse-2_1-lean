module

public import CriticalCollapse.Proofs.RrChainB.ConsBondiPullback
public import CriticalCollapse.Proofs.RrChainB.ConsMixedMajorants
public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric
public import CriticalCollapse.Proofs.Prio7.SourceOutgoingGammaBounds

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- RR-63-DC2-CONS §4.3: I-h at order two on the two actual Bondi images. -/
theorem rr63Dc2Cons_sourceGammabarSecond {n : ℕ} {L eta : ℝ}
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
      let GB := fun q => -2*partialU S.domain S.radius (Function.invFunOn chart S.domain q)
      let GE := fun q => -2*partialU D S.radiusEps (Function.invFunOn chartE D q)
      ∀ p ∈ D,
        |partialV BE (partialV BE GE) (chartE p)-partialV B (partialV B GB) (chart p)| ≤
          C*eps*|p.1/p.2|^(c^2+1+4*theta) := by
  intro theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one hden).2 (by linarith only [hnR]))
  have hInv := (one_le_inv₀ ht0).mpr ht1
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨G0,hG0,UG,hUG,_,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨E1,hE1,U1,hU1,e1,he1,H1⟩ := Prio7.rr63Db_sourceGammaSharp hn hL ht
  obtain ⟨M,hM,UM,hUM,_,eM,heM,heM16,heMP,HM⟩ := Prio7.rr63Dc2_sourceOutgoingGammaBounds hn hL ht
  obtain ⟨_,_,UR,hUR,eR,heR,HR⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  let U := min UK (min UA (min UG (min U1 (min UM (min UR UO)))))
  let e := min eK (min e1 (min eM eR))
  let F := K+E1+M+G0^2
  let C := 1+|L| *(5*F+4*F^2+16*F^2*W)
  have hF : 0 < F := by dsimp [F]; positivity
  have hG00 := zero_le_one.trans hG0
  have hKF : K ≤ F := by dsimp [F]; nlinarith only [hE1,hM,sq_nonneg G0]
  have hE1F : E1 ≤ F := by dsimp [F]; nlinarith only [hK,hM,sq_nonneg G0]
  have hMF : M ≤ F := by dsimp [F]; nlinarith only [hK,hE1,sq_nonneg G0]
  have hGF : G0^2 ≤ F := by dsimp [F]; linarith only [hK,hE1,hM]
  refine ⟨C,by dsimp [C]; positivity,U,
    lt_min hUK (lt_min hUA (lt_min hUG (lt_min hU1 (lt_min hUM (lt_min hUR hUO.1))))),
    e,lt_min heK (lt_min he1 (lt_min heM heR)),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D chart chartE B BE GB GE p hp
  obtain ⟨hUK',hUA',hUG',hU1',hUM',hUR',hUO'⟩ :
      U ≤ UK ∧ U ≤ UA ∧ U ≤ UG ∧ U ≤ U1 ∧ U ≤ UM ∧ U ≤ UR ∧ U ≤ UO := by simp [U,min_le_iff]
  obtain ⟨heK',he1',heM',heR'⟩ :
      e ≤ eK ∧ e ≤ e1 ∧ e ≤ eM ∧ e ≤ eR := by simp [e,min_le_iff]
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he0 := he.1
  have he16' := heM'.trans heM16
  have heP4' := heM'.trans heMP
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hei : eps ∈ Icc (0:ℝ) 1 := ⟨he0.le,he1⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hU1 := hUA'.trans hUA1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he0.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he0 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP4'))
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hBg := HA U e hUA' he16' heP4' c hc uIn hu eps he S hdomB hdomE hdB
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hcl : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hdomE]
    exact (HO c hc uIn (liftU hUO') eps (liftE he16')).2.2
  have hpU := hpR.2.1.trans_lt (uEps_neg he0)
  have hpV := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps _ hL hce hpU)
  let V := |p.2|
  let X := |p.1/p.2|
  let Q := X^theta
  let s := X^(c^2)
  let u := |p.1|
  have hV0 : 0 < V := abs_pos.mpr hpV.ne
  have hX1 : 1 ≤ X := by
    dsimp [X]
    rw [abs_div,le_div_iff₀ hV0,one_mul,abs_of_neg hpU]
    dsimp only [V]
    rw [abs_of_neg hpV]
    exact neg_le_neg hpR.2.2.1
  have hX0 := zero_lt_one.trans_le hX1
  have hXu : X*V = u := by dsimp only [X,V,u]; rw [abs_div,div_mul_cancel₀ _ hV0.ne']
  have hs0 : 0 ≤ s := Real.rpow_nonneg hX0.le _
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hX0.le _
  obtain ⟨_,_,_,_,hr,hrU,_,_,_,_,_,_,_⟩ := hBg p hp
  have hpow : 0 ≤ 2-c^2*(c^2+1) := by
    have H := mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)
    nlinarith only [H]
  have hW0 := HW c eps uIn hc he0 he16 hu1 p hpR u (abs_nonneg _) le_rfl
  have huw : u^2*s ≤ W := hW0.trans (mul_le_of_le_one_right hW.le (Real.rpow_le_one
    (abs_nonneg uIn) (huAbs.trans hU1) hpow))
  have hr2 : (S.radius p)^2*s ≤ W := (by gcongr : (S.radius p)^2*s ≤ u^2*s).trans huw
  let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
  let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
  let gD := fun q => S.OmegaSq q/partialV D S.radius q
  have hradB : ContDiffOn ℝ 3 S.radius S.domain := S.solution.2.2.2.1.of_le (by norm_num)
  have hradE : ContDiffOn ℝ 3 S.radiusEps D := hsE.2.2.2.1.of_le (by norm_num)
  have hV0d : ∀ q ∈ D, 0 < partialV D S.radius q := fun q hq =>
    (by norm_num : (0:ℝ) < 1/2).trans_le (hBg q hq).2.2.2.2.2.2.1
  have hV0e : ∀ q ∈ D, 0 < partialV D S.radiusEps q :=
    rrF1D_epsilonOutgoing hL.le hce (uEps_neg he0) S hdomE rfl hdE
  have hpB : (1/4:ℝ) ≤ partialV D S.radius p :=
    (by norm_num : (1/4:ℝ) ≤ 1/2).trans (hBg p hp).2.2.2.2.2.2.1
  have hpE : (1/4:ℝ) ≤ partialV D S.radiusEps p :=
    (HR c hc uIn (liftU hUR') eps (liftE heR') S hdomB hdomE hdB hdE p hp).2.2.1.1
  obtain ⟨hGreg,hGpos,hGbound⟩ := HG c uIn hc hu.2 (huAbs.trans hUG') S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at hGreg hGpos hGbound
  have hgEq : EqOn gD g D := by
    intro q hq
    dsimp [gD,g]
    rw [Model2.partialV_subset hsub hsE.2.1 hq
      (hradB.differentiableOn (by norm_num) q (hsub hq))]
  have hV0b : ∀ q ∈ S.domain, 0 < partialV S.domain S.radius q := by
    intro q hq
    by_contra! hbad
    exact (div_nonpos_of_nonneg_of_nonpos (S.solution.2.2.2.2.2.1 q hq).le hbad).not_gt
      (hGpos q hq)
  have hlog : ContDiffOn ℝ 1 (fun q => Real.log (g q)) S.domain :=
    (hGreg.of_le (by norm_num)).log (fun q hq => (hGpos q hq).ne')
  have eLog : EqOn (fun q => Real.log (gD q)) (fun q => Real.log (g q)) D :=
    fun q hq => congrArg Real.log (hgEq hq)
  have hlog₁ : |partialV D (fun q => Real.log (gD q)) p| ≤ G0/V := by
    rw [partialV_congr eLog hp,Model2.partialV_subset hsub hsE.2.1 hp
      (hlog.differentiableOn (by norm_num) p (hsub hp))]
    exact (hGbound p (hsub hp)).2.2
  have hGDreg : ContDiffOn ℝ 1 gD D := ((hGreg.of_le (by norm_num)).mono hsub).congr hgEq
  have hgDpos : 0 < gD p := (hgEq hp).symm ▸ hGpos p (hsub hp)
  have hgSize : |gD p| ≤ G0*s := by rw [hgEq hp]; exact (hGbound p (hsub hp)).1
  have hgJet : partialV D gD p = gD p*partialV D (fun q => Real.log (gD q)) p := by
    rw [GT03.partialV_log (hsE.2.1 p hp) (hGDreg.differentiableOn (by norm_num) p hp) hgDpos.ne']
    field_simp [hgDpos.ne']
    rfl
  have hgV : |partialV D gD p| ≤ F*s/V := by
    rw [hgJet,abs_mul]
    calc
      _ ≤ (G0*s)*(G0/V) := mul_le_mul hgSize hlog₁ (abs_nonneg _) (by positivity)
      _ = G0^2*s/V := by ring
      _ ≤ _ := by gcongr
  have hgEV := (HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE p hp).2
  have hgeV : |partialV D ge p| ≤ F*s/V*Q := by
    change |partialV D ge p| ≤ M/V*X^(c^2+theta) at hgEV
    rw [Real.rpow_add hX0] at hgEV
    calc _ ≤ F/V*(s*Q) := hgEV.trans (by gcongr)
         _ = _ := by ring
  let dg := fun q => ge q-gD q
  have eD1 : EqOn (fun q => ge q-g q) dg D := fun q hq => by dsimp [dg]; rw [hgEq hq]
  have ⟨hΓ0,hΓ1⟩ := H1 c hc uIn (liftU hU1') eps (liftE he1') S hdomB hdomE hdB hdE p hp
  have hGamma0 : |ge p-gD p| ≤ F*eps*s*Q := by
    change |ge p-g p| ≤ E1*eps*X^(c^2+theta) at hΓ0
    rw [Real.rpow_add hX0] at hΓ0
    rw [hgEq hp]
    calc _ ≤ F*eps*(s*Q) := hΓ0.trans (by gcongr)
         _ = _ := by ring
  change |partialV D (fun q => ge q-g q) p| ≤ E1*eps*V⁻¹*X^(c^2+theta) at hΓ1
  rw [partialV_congr eD1 hp,Real.rpow_add hX0] at hΓ1
  have hGEr : ContDiffOn ℝ 1 ge D := ((Gt36.gt36_forward_regularity hsE hV0e).2.1.of_le (by norm_num))
  have hGma : |partialV D ge p-partialV D gD p| ≤ F*eps*s/V*Q := by
    have e : partialV D dg p = partialV D ge p-partialV D gD p :=
      partialV_sub (hsE.2.1 p hp) (hGEr.differentiableOn (by norm_num) p hp)
        (hGDreg.differentiableOn (by norm_num) p hp)
    rw [← e]
    calc _ ≤ E1*eps*s/V*Q := hΓ1.trans_eq (by ring)
         _ ≤ _ := by gcongr
  let dr := radiusDifference S.radius S.radiusEps
  have Hd := HK c hc uIn (liftU hUK') eps (liftE heK') S hdomB hdomE hdB hdE p hp
  have hD0r : |S.radiusEps p-S.radius p| ≤ F*eps*S.radius p := by
    have hu0 : u ≤ 1 := by
      change |p.1| ≤ 1
      rw [abs_of_neg hpU]
      linarith only [hpR.1,hu1]
    have H : S.radius p*u ≤ 1 := by
      calc _ ≤ u*u := mul_le_mul_of_nonneg_right hrU (abs_nonneg _)
           _ ≤ 1 := by nlinarith only [mul_nonneg (abs_nonneg p.1) (sub_nonneg.mpr hu0),hu0]
    calc
      _ ≤ K*eps*(S.radius p)^2*u := Hd.2.2.2.2
      _ = K*eps*S.radius p*(S.radius p*u) := by ring
      _ ≤ K*eps*S.radius p := mul_le_of_le_one_right (by positivity) H
      _ ≤ _ := by gcongr
  have eR₁ : partialV D dr p = partialV D S.radiusEps p-partialV D S.radius p :=
    partialV_sub (hsE.2.1 p hp) (hradE.differentiableOn (by norm_num) p hp)
      ((hradB.mono hsub).differentiableOn (by norm_num) p hp)
  have hD1r := Hd.2.2.1
  have hdR₁ : |partialV D S.radiusEps p-partialV D S.radius p| ≤ F*eps*(S.radius p)^2*s*Q := by
    change |partialV D dr p| ≤ K*eps*(S.radius p)^2*X^(c^2+theta) at hD1r
    rw [Real.rpow_add hX0] at hD1r
    rw [← eR₁]
    calc _ ≤ F*eps*(S.radius p)^2*(s*Q) := hD1r.trans (by gcongr)
         _ = _ := by ring
  have hrV : S.radius p/V ≤ X := (div_le_iff₀ hV0).2 (hXu.symm ▸ hrU)
  have HMj := rr63Dc2Cons_gammabarFromGamma hr hV0 hX1 hs0 hQ0 he0.le hF.le hW.le hrV hr2
    hpB hpE hGamma0 hGma hgV hgeV hD0r hdR₁
  have hGeo := epsilonRegion_compact_slices uIn (uEps eps) c L eps
  rw [← hdomE] at hGeo
  have hInvE := Gt36.gt36_compact_chart hsE.2.1 hGeo.1 hGeo.2 hradE hV0e
  have hInvB := rr63Dc2Cons_backgroundInverseC3
    (show 0 ≤ c^2+2 by positivity) (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num))
    (hdomB ▸ S.solution.2.1) (hdomB ▸ hradB) (hdomB ▸ hV0b)
  rw [← hdomB] at hInvB
  have eGB := rr63Dc2Cons_backgroundGammabar S.solution hsub hsE.2.1 hcl hV0b hV0d hInvB.1
    (hInvB.2.of_le (by norm_num)) hp
  have eGE := rr63Dc2Cons_backgroundGammabar hsE Subset.rfl hsE.2.1 hcl hV0e hV0e hInvE.1.injOn
    (hInvE.2.2.2.2.of_le (by norm_num)) hp
  change partialV B (partialV B GB) (chart p) = _ at eGB
  change partialV BE (partialV BE GE) (chartE p) = _ at eGE
  rw [eGB,eGE]
  have e : ∀ a b : ℝ, |(-L)*a-(-L)*b| = |L| *|a-b| := by
    intro a b
    rw [← mul_sub,abs_mul,abs_neg]
  rw [e]
  have hS : X*s*Q ≤ X^(c^2+1+4*theta) := by
    calc
      _ = X^(1:ℝ)*X^(c^2)*X^theta := by rw [Real.rpow_one]
      _ = X^(1+c^2+theta) := by rw [← Real.rpow_add hX0,← Real.rpow_add hX0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [ht0])
  have hC : |L| *(5*F+4*F^2+16*F^2*W) ≤ C := by dsimp only [C]; linarith
  calc
    _ ≤ |L| *((5*F+4*F^2+16*F^2*W)*(eps*X*s*Q)) :=
      mul_le_mul_of_nonneg_left HMj (abs_nonneg _)
    _ = (|L| *(5*F+4*F^2+16*F^2*W))*eps*(X*s*Q) := by ring
    _ ≤ _ := by gcongr

end CriticalCollapse.RrChainB
