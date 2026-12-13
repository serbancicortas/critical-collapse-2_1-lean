module

public import CriticalCollapse.Proofs.RrChainB.E2ScalarWeights
public import CriticalCollapse.Proofs.RrChainB.ConsScalarMajorants
public import CriticalCollapse.Proofs.RrChainB.ConsBondiPullback
public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric
public import CriticalCollapse.Proofs.Prio7.SourceSecondScalar

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294 Alg30

private theorem consScalarLoss {B V r c theta eps X : ℝ}
    (hB : 0 ≤ B) (hV : 0 < V) (hr : 0 ≤ r) (he : 0 ≤ eps)
    (ht : 0 < theta) (hX : 1 ≤ X) :
    B*(eps*theta⁻¹^2*r/V*X^(c^2)*X^theta/(X^(-1/2:ℝ))) ≤
      (1+B*theta⁻¹^2)*eps*r/V*X^(c^2+1/2+4*theta) := by
  have hx := zero_lt_one.trans_le hX
  have hh : (X^(-1/2:ℝ))⁻¹ = X^(1/2:ℝ) := by
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hx.le,inv_inv]
  have H : X^(c^2)*X^theta*X^(1/2:ℝ) ≤ X^(c^2+1/2+4*theta) := by
    rw [← Real.rpow_add hx,← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [ht])
  have hcoef : B*theta⁻¹^2 ≤ 1+B*theta⁻¹^2 := by linarith
  rw [div_eq_mul_inv,hh]
  calc
    _ = (B*theta⁻¹^2)*eps*r/V*(X^(c^2)*X^theta*X^(1/2:ℝ)) := by ring
    _ ≤ _ := by gcongr

/-- Linearity gives the two outgoing epsilon scalar jets as the scaled
background jets plus the corresponding difference jets. -/
private theorem consOutgoingScalarDifferenceJets {D : Set (ℝ × ℝ)} {phi phiE : ℝ × ℝ → ℝ}
    {eps : ℝ} (hD : UniqueDiffOn ℝ D)
    (hphi : ContDiffOn ℝ 2 phi D) (hphiE : ContDiffOn ℝ 2 phiE D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D phiE p = (1-eps)*partialV D phi p+
      partialV D (scalarDifference phi phiE eps) p ∧
    partialV D (partialV D phiE) p = (1-eps)*partialV D (partialV D phi) p+
      partialV D (partialV D (scalarDifference phi phiE eps)) p := by
  have h1 : EqOn (partialV D (scalarDifference phi phiE eps))
      (fun q => partialV D phiE q-(1-eps)*partialV D phi q) D := by
    intro q hq
    have hf := hphi.differentiableOn (by norm_num) q hq
    have hfe := hphiE.differentiableOn (by norm_num) q hq
    unfold scalarDifference
    rw [partialV_sub (hD q hq) hfe (hf.const_mul _),GT03.partialV_const_mul _ (hD q hq) hf]
  constructor
  · rw [h1 hp]; ring
  · have dphi := differentiableWithinAt_partialV hphi hD hp
    have dphiE := differentiableWithinAt_partialV hphiE hD hp
    rw [partialV_congr h1 hp,partialV_sub (hD _ hp) dphiE (dphi.const_mul _),
      GT03.partialV_const_mul _ (hD _ hp) dphi]
    ring

private theorem consScalarGeometry
    {D E : Set (ℝ × ℝ)} {r rE phi phiE : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {eps : ℝ}
    (hp : p ∈ E) (hsub : E ⊆ D) (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hcompact : IsCompact E) (hslices : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ E}).OrdConnected)
    (hrB : ContDiffOn ℝ 3 r D) (hfB : ContDiffOn ℝ 2 phi D)
    (hrE : ContDiffOn ℝ 3 rE E) (hfE : ContDiffOn ℝ 2 phiE E)
    (hVB : ∀ q ∈ D, 0 < partialV D r q) (hVE : ∀ q ∈ E, 0 < partialV E rE q)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hInv : ContDiffOn ℝ 2 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D))
    (hP : 1/4 ≤ partialV E r p) (hPE : 1/4 ≤ partialV E rE p) :
    let B := Gt36.bondiMap r '' D
    let BE := Gt36.bondiMap rE '' E
    let ph := fun q => phi (Function.invFunOn (Gt36.bondiMap r) D q)
    let phe := fun q => phiE (Function.invFunOn (Gt36.bondiMap rE) E q)
    let f := scalarDifference phi phiE eps
    let dr := radiusDifference r rE
    |partialV BE (partialV BE phe) (Gt36.bondiMap rE p)-
      (1-eps)*partialV B (partialV B ph) (Gt36.bondiMap r p)| ≤
      16*|partialV E (partialV E f) p|+
      128*|(1-eps)*partialV E (partialV E phi) p| *|partialV E dr p|+
      64*|partialV E (partialV E dr) p| *|partialV E phiE p|+
      64*|partialV E (partialV E r) p| *|partialV E f p|+
      768*|partialV E (partialV E r) p| *|(1-eps)*partialV E phi p| *|partialV E dr p| := by
  intro B BE ph phe f dr
  have eB := rr63Dc2Cons_backgroundRepresentative hsub hD hE
    (hrB.of_le (by norm_num)) hfB (fun _ _ => rfl) hVB hi hInv hp
  have eE := rr63Dc2Cons_secondPullback hE hcompact hslices hrE hfE hVE hp
  change partialV B (partialV B ph) _ = _ at eB
  change partialV BE (partialV BE phe) _ = _ at eE
  rw [eB,eE]
  have hBound := rr63Dc2Cons_secondRadialBound r rE phi phiE (1-eps) p hP hPE
  have hrad : ContDiffOn ℝ 2 r E := (hrB.of_le (by norm_num)).mono hsub
  have hradE : ContDiffOn ℝ 2 rE E := hrE.of_le (by norm_num)
  have eR₁ : EqOn (partialV E dr) (fun q => partialV E rE q-partialV E r q) E :=
    fun q hq => partialV_sub (hE q hq) (hradE.differentiableOn (by norm_num) q hq)
      (hrad.differentiableOn (by norm_num) q hq)
  have eR₁p : partialV E dr p = partialV E rE p-partialV E r p := eR₁ hp
  have eR₂ : partialV E (partialV E dr) p = partialV E (partialV E rE) p-partialV E (partialV E r) p := by
    rw [partialV_congr eR₁ hp,partialV_sub (hE p hp)
      (differentiableWithinAt_partialV hradE hE hp) (differentiableWithinAt_partialV hrad hE hp)]
  have jets := consOutgoingScalarDifferenceJets (eps := eps) hE (hfB.mono hsub) hfE hp
  have eφ1 : partialV E f p = partialV E phiE p-(1-eps)*partialV E phi p := by linarith only [jets.1]
  have eφ2 : partialV E (partialV E f) p =
      partialV E (partialV E phiE) p-(1-eps)*partialV E (partialV E phi) p := by
    linarith only [jets.2]
  rw [← eR₁p,← eR₂,← eφ1,← eφ2] at hBound
  exact hBound

/-- RR-63-DC2-CONS §4.1: the I-j second radial scalar estimate
on the two actual Bondi images at the prescribed paired points. -/
theorem rr63Dc2Cons_sourceScalarSecond {n : ℕ} {L eta : ℝ}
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
      let B := Gt36.bondiMap S.radius '' S.domain
      let BE := Gt36.bondiMap S.radiusEps '' D
      let ph := fun q => S.phi (Function.invFunOn (Gt36.bondiMap S.radius) S.domain q)
      let phe := fun q => S.phiEps (Function.invFunOn (Gt36.bondiMap S.radiusEps) D q)
      ∀ p ∈ D,
        |partialV BE (partialV BE phe) (Gt36.bondiMap S.radiusEps p)-
          (1-eps)*partialV B (partialV B ph) (Gt36.bondiMap S.radius p)| ≤
          C*eps*S.radius p/|p.2| *|p.1/p.2|^(c^2+1/2+4*theta) := by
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
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨G,hG,UG,hUG,_,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨D2,hD2,T2,hT2,U2,hU2,e2,he2,H2⟩ := Prio7.rr63Dc2_sourceSecondScalar hn hL heta
  obtain ⟨UI,hUI,eI,heI,I,hI,TI,hTI,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  obtain ⟨T,hT,HT⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨eP,heP,heP16,HP⟩ := RrChainA.rrP_regionWidths hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hx : x = 1-1/(2*(n:ℝ)) := by dsimp [x]; field_simp
  have hx1 : x < 1 := by rw [hx]; linarith only [show 0 < 1/(2*(n:ℝ)) by positivity]
  have hpow : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by
      dsimp [x]
      exact add_pos_of_nonneg_of_pos
        (div_nonneg (by linarith only [hnR]) (by positivity)) (by norm_num))]
  let Q0 := max T2 TI
  have hQ0 : 0 < Q0 := hT2.trans_le (le_max_left _ _)
  obtain ⟨Us,hUs,Hs⟩ := LocRi191.improveA3_small_rpow Q0 _ hQ0.le hpow
  let U := min UK (min UM (min UB (min UA (min UG (min U2 (min UI Us))))))
  let eP4 := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eK (min eM (min eB (min e2 (min eI (min eP eP4)))))
  let F := A+D2+I+M+K+B
  let Cphi := F*(1+theta⁻¹*T+2*W)
  let C := 1+(16*Cphi+192*Cphi^2+192*Cphi^2*W+768*Cphi^3*W)*theta⁻¹^2
  have hA0 := zero_le_one.trans hA
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hphiF : F ≤ Cphi := by
    dsimp [Cphi]
    nlinarith only [mul_nonneg hF (show 0 ≤ theta⁻¹*T+2*W by positivity)]
  refine ⟨C,by dsimp [C,Cphi]; positivity,U,
    lt_min hUK (lt_min hUM (lt_min hUB (lt_min hUA (lt_min hUG (lt_min hU2 (lt_min hUI hUs)))))),
    e,lt_min heK (lt_min heM (lt_min heB (lt_min he2 (lt_min heI
      (lt_min heP (by dsimp [eP4]; positivity)))))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D BD BE ph phe p hp
  have hhU : U ≤ UK ∧ U ≤ UM ∧ U ≤ UB ∧ U ≤ UA ∧ U ≤ UG ∧ U ≤ U2 ∧ U ≤ UI ∧ U ≤ Us := by
    simp [U,min_le_iff]
  obtain ⟨hUK',hUM',hUB',hUA',hUG',hU2',hUI',hUs'⟩ := hhU
  have hhE : e ≤ eK ∧ e ≤ eM ∧ e ≤ eB ∧ e ≤ e2 ∧ e ≤ eI ∧ e ≤ eP ∧ e ≤ eP4 := by
    simp [e,min_le_iff]
  obtain ⟨heK',heM',heB',he2',heI',heP',heP4'⟩ := hhE
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he0 := he.1
  have he16' := heP'.trans heP16
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hei : eps ∈ Icc (0:ℝ) 1 := ⟨he0.le,he1⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hU1 := hUA'.trans hUA1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Q0) := by
    have H := Hs |uIn| ⟨abs_nonneg _,huAbs.trans hUs'⟩
    rw [hc]
    apply (le_div_iff₀ (show 0 < 2*Q0 by positivity)).2
    nlinarith only [H]
  have reduceT {Z : ℝ} (hz : 0 < Z) (h : Z ≤ Q0) : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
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
  have ⟨hpU,hpV,_,_,hpone,_,_,hlogX⟩ :=
    HP c eps uIn hc he0 (he.2.le.trans ((min_le_left _ _).trans heP')) hu1 p hpR
  let V := |p.2|
  let X := |p.1/p.2|
  let h := X^(-1/2:ℝ)
  let Q := X^theta
  let j := theta⁻¹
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
  have huX : u = V*X := by rw [mul_comm,hXu]
  have hhpos : 0 < h := Real.rpow_pos_of_pos hX0 _
  have hh0 := hhpos.le
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hh2 : X*h^2 = 1 := by
    dsimp [h]
    rw [← Real.rpow_two,← Real.rpow_mul hX0.le,show (-1/2:ℝ)*2 = -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ hX0.ne']
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hX1 ht0.le
  have hs0 : 0 ≤ s := Real.rpow_nonneg hX0.le _
  obtain ⟨_,hφv,hφvv,_,hr,hrU,_,_,_,_,_,hRvV,_⟩ := hBg p hp
  have hW0 := HW c eps uIn hc he0 he16 hu1 p hpR u (abs_nonneg _) le_rfl
  have huw : u^2*s ≤ W := hW0.trans (mul_le_of_le_one_right hW.le (Real.rpow_le_one
    (abs_nonneg uIn) (huAbs.trans hU1) (by simpa only [hc] using hpow.le)))
  have hru := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hrU (abs_nonneg _)).trans_eq
    (by ring)) hs0).trans huw
  have hr2 : (S.radius p)^2*s ≤ W := (by gcongr : (S.radius p)^2*s ≤ u^2*s).trans huw
  have htheta : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
  have hshift : c^2+theta ≤ 1 := by linarith only [htheta,hc1]
  have hshiftPow : 0 ≤ 2-(c^2+theta)*(c^2+theta+1) := by
    have H := mul_nonneg (sub_nonneg.mpr hshift) (show 0 ≤ c^2+theta+2 by positivity)
    nlinarith only [H]
  have hT0 := HT c eps uIn (c^2+theta) hc (le_add_of_nonneg_right ht0.le) hshift he0 he16 hu1
    p hpR (S.radius p) hr hrU
  have hr2Q : (S.radius p)^2*s*Q ≤ T := by
    rw [mul_assoc,← Real.rpow_add hX0]
    exact hT0.trans (mul_le_of_le_one_right hT.le (Real.rpow_le_one (abs_nonneg _)
      (huAbs.trans hU1) hshiftPow))
  have hAF : A ≤ F := by dsimp [F]; linarith only [hD2,hI,hM,hK,hB]
  have hIF : I ≤ F := by dsimp [F]; linarith only [hA0,hD2,hM,hK,hB]
  have hDF : D2 ≤ F := by dsimp [F]; linarith only [hA0,hI,hM,hK,hB]
  have hid (a : ℝ) : |p.1|^a*|p.2|^(-a-1) = V⁻¹*X^a :=
    (Prio7.rr63Dc2_similarityWeightIdentities (s := a) hpU.ne hpV.ne).2.2.2
  have hφv' : |partialV D S.phi p| ≤ F/V*h := by
    have H := (Prio7.rr63Dc2_similarityWeightIdentities (s := c^2) hpU.ne hpV.ne).1
    rw [H] at hφv
    exact hφv.trans (by
      change A*(V⁻¹*h) ≤ _
      calc _ ≤ F*(V⁻¹*h) := by gcongr
           _ = _ := by ring)
  have hφvv' : |partialV D (partialV D S.phi) p| ≤ F*(V⁻¹^2*h+S.radius p/V*s) := by
    have H : |partialV D (partialV D S.phi) p| ≤ A*
        (|p.1|^(-1/2:ℝ)*|p.2|^(-3/2:ℝ)+S.radius p*(|p.1|^(c^2)*|p.2|^(-c^2-1))) :=
      hφvv.trans_eq (by ring)
    rw [(Prio7.rr63Dc2_similarityWeightIdentities (s := c^2) hpU.ne hpV.ne).2.1,
      hid (c^2)] at H
    exact H.trans (by
      calc _ ≤ F*(V⁻¹^2*h+S.radius p*(V⁻¹*s)) := by gcongr
           _ = _ := by ring)
  let f := scalarDifference S.phi S.phiEps eps
  have hI0 := (HI c hc uIn (liftU hUI') (reduceT hTI (le_max_right _ _)) eps (liftE heI')
    S hdomB hdomE hdB hdE p hp).2.2.1
  have hAV0 := H2 c hc uIn (liftU hU2') (reduceT hT2 (le_max_left _ _)) eps (liftE he2')
    S hdomB hdomE hdB hdE p hp
  have hA1 : |partialV D f p| ≤ F*eps*j*(S.radius p)^2/V*s*h*Q := by
    change |partialV D f p| ≤ I*eps*j*(S.radius p)^2*
      (|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) at hI0
    have hex : -c^2-1/2-theta = -(c^2-1/2+theta)-1 := by ring
    rw [hex,hid (c^2-1/2+theta),Real.rpow_add hX0,Real.rpow_sub hX0] at hI0
    have hInvH : (X^(1/2:ℝ))⁻¹ = h := by
      dsimp only [h]
      rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv,hInvH] at hI0
    exact hI0.trans (by calc _ ≤ F*eps*j*(S.radius p)^2*(V⁻¹*(s*h*Q)) := by gcongr
                            _ = _ := by ring)
  have hA2 : |partialV D (partialV D f) p| ≤ F*eps*j^2*S.radius p/V*s*Q := by
    have HA : |partialV D (partialV D f) p| ≤ D2*eps*j^2*S.radius p*
        (|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta)) := hAV0.trans_eq (by ring)
    rw [show -c^2-1-theta = -(c^2+theta)-1 by ring,hid (c^2+theta),Real.rpow_add hX0] at HA
    exact HA.trans (by calc _ ≤ F*eps*j^2*S.radius p*(V⁻¹*(s*Q)) := by gcongr
                             _ = _ := by ring)
  have hMetric := HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE
  have hBpos : ∀ q ∈ D, 0 < partialV D S.radius q := fun q hq =>
    (by norm_num : (0:ℝ) < 1/2).trans_le (hBg q hq).2.2.2.2.2.2.1
  have hEpos : ∀ q ∈ D, 0 < partialV D S.radiusEps q := fun q hq => by
    have H := (hMetric q hq).2.2.1.1
    linarith only [H]
  have hrv : (1/4:ℝ) ≤ partialV D S.radius p :=
    (by norm_num : (1/4:ℝ) ≤ 1/2).trans (hBg p hp).2.2.2.2.2.2.1
  have hR2 : |partialV D (partialV D S.radius) p| ≤ F*S.radius p*X*s := by
    apply hRvV.trans
    change A*S.radius p*X^(c^2+1) ≤ _
    rw [Real.rpow_add hX0,Real.rpow_one]
    calc _ ≤ F*S.radius p*(s*X) := by gcongr
         _ = _ := by ring
  have jets := consOutgoingScalarDifferenceJets (eps := eps) hsE.2.1
    (hsB.2.2.2.2.1.of_le (by norm_num)) (hsE.2.2.2.2.1.of_le (by norm_num)) hp
  have hscl := rr63Dc2E2_scalarWeights hV0 hr hs0 ⟨hh0,hh1⟩ hQ1 hInv hei hF hW.le hT.le
    hXu hh2 hru hr2Q hφv' hφvv' hA1 hA2 rfl rfl jets.1 jets.2
  let dr := radiusDifference S.radius S.radiusEps
  have Hd := HB c hc uIn (liftU hUB') eps (liftE heB') S hdomB hdomE hdB hdE p hp
  have Hc := HK c hc uIn (liftU hUK') eps (liftE heK') S hdomB hdomE hdB hdE p hp
  have hD1r := Hc.2.2.1
  have hD2r := Hd.2.2.2.2.1
  have hKF : K ≤ F := by dsimp [F]; linarith only [hA0,hD2,hI,hM,hB]
  have hBF : B ≤ F := by dsimp [F]; linarith only [hA0,hD2,hI,hM,hK]
  have hD1r' : |partialV D dr p| ≤ Cphi*eps*(S.radius p)^2*s*Q := by
    change |partialV D dr p| ≤ K*eps*(S.radius p)^2*X^(c^2+theta) at hD1r
    rw [Real.rpow_add hX0] at hD1r
    calc _ ≤ K*eps*(S.radius p)^2*(s*Q) := hD1r
         _ ≤ Cphi*eps*(S.radius p)^2*(s*Q) := by gcongr; exact hKF.trans hphiF
         _ = _ := by ring
  have hD2r' : |partialV D (partialV D dr) p| ≤
      Cphi*eps*j*S.radius p*X*s*Q := by
    change |partialV D (partialV D dr) p| ≤ B*eps*j*S.radius p*X^(c^2+1+theta) at hD2r
    rw [Real.rpow_add hX0 (c^2+1),Real.rpow_add hX0 (c^2) 1,Real.rpow_one] at hD2r
    calc _ ≤ B*eps*j*S.radius p*(s*X*Q) := hD2r
         _ ≤ Cphi*eps*j*S.radius p*(s*X*Q) := by gcongr; exact hBF.trans hphiF
         _ = _ := by ring
  have hBgRad : ContDiffOn ℝ 3 S.radius S.domain := S.solution.2.2.2.1.of_le (by norm_num)
  have hBgPhi : ContDiffOn ℝ 2 S.phi S.domain := S.solution.2.2.2.2.1.of_le (by norm_num)
  have hBgV : ∀ q ∈ S.domain, 0 < partialV S.domain S.radius q := by
    obtain ⟨_,hGpos,_⟩ := HG c uIn hc hu.2 (huAbs.trans hUG') S.OmegaSq S.radius S.phi
      (hdomB ▸ S.solution) (hdomB ▸ hdB)
    rw [← hdomB] at hGpos
    intro q hq
    by_contra! hbad
    exact (div_nonpos_of_nonneg_of_nonpos (S.solution.2.2.2.2.2.1 q hq).le hbad).not_gt
      (hGpos q hq)
  have hK0 : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hInvB := rr63Dc2Cons_backgroundInverseC3
      (show 0 ≤ c^2+2 by positivity) hK0
      (hdomB ▸ S.solution.2.1) (hdomB ▸ hBgRad) (hdomB ▸ hBgV)
  rw [← hdomB] at hInvB
  have hGeo := epsilonRegion_compact_slices uIn (uEps eps) c L eps
  rw [← hdomE] at hGeo
  have hPE := (hMetric p hp).2.2.1.1
  have hBound := consScalarGeometry (eps := eps) hp hsub S.solution.2.1 hsE.2.1 hGeo.1 hGeo.2
    hBgRad hBgPhi (hsE.2.2.2.1.of_le (by norm_num)) (hsE.2.2.2.2.1.of_le (by norm_num))
    hBgV hEpos hInvB.1 (hInvB.2.of_le (by norm_num)) hrv hPE
  have hsc₂ : |(1-eps)*partialV D (partialV D S.phi) p| ≤
      Cphi*(V⁻¹^2*h+S.radius p/V*s) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he0])).trans
      (hφvv'.trans (by gcongr))
  have hrV : S.radius p/V ≤ X := by
    exact (div_le_iff₀ hV0).2 (hXu.symm ▸ hrU)
  have hRow := rr63Dc2Cons_scalarSecondMajorants hr hV0 hX1 hhpos hh2 hs0
    (zero_le_one.trans hQ1) hInv he0.le (show 0 ≤ Cphi by dsimp [Cphi]; positivity) hW.le
    hrV hr2 hscl.2.1 hscl.1 hsc₂ (hA1.trans (by gcongr))
    (hA2.trans (by gcongr)) hD1r' hD2r' (hR2.trans (by gcongr))
  have hLoss := consScalarLoss (c := c) (B := 16*Cphi+192*Cphi^2+192*Cphi^2*W+768*Cphi^3*W)
    (by dsimp [Cphi]; positivity) hV0 hr he0.le ht0 hX1
  exact (hBound.trans hRow).trans hLoss

end CriticalCollapse.RrChainB
