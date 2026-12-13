module

public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric
public import CriticalCollapse.Proofs.Prio7.IncomingRadiusRecovery

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- The scaled background scalar and the I2 outgoing difference yield
the epsilon outgoing scalar weight used in the incoming lapse equation. -/
private theorem incomingScalarFirstMajorant
    {D : Set (ℝ × ℝ)} {phi phiE : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D q) (hf : DifferentiableWithinAt ℝ phi D q)
    (hfe : DifferentiableWithinAt ℝ phiE D q) {eps A I E Ecap M W V : ℝ}
    (he : eps ∈ Icc (0:ℝ) 1) (hI : 0 ≤ I) (hE : 0 ≤ E)
    (hEc : E ≤ Ecap) (hM : 0 ≤ M) (hW : 0 ≤ W) (hV : 0 ≤ V) (hMW : M ≤ W)
    (hδ : |partialV D (scalarDifference phi phiE eps) q| ≤ I*E*M*V)
    (hbg : |partialV D phi q| ≤ A*V) :
    |partialV D phiE q| ≤ (A+I*Ecap*W)*V := by
  have hEq : partialV D phiE q =
      partialV D (scalarDifference phi phiE eps) q+(1-eps)*partialV D phi q := by
    unfold scalarDifference
    rw [partialV_sub hD hfe (hf.const_mul _),GT03.partialV_const_mul _ hD hf]
    ring
  rw [hEq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he.2)]
  have H := mul_le_of_le_one_left (abs_nonneg (partialV D phi q))
    (by linarith only [he.1] : 1-eps ≤ 1)
  have hEc0 := hE.trans hEc
  have h' : I*E*M*V ≤ I*Ecap*W*V := by gcongr
  exact ((add_le_add (hδ.trans h') (H.trans hbg))).trans_eq (by ring)

/-- Convert the non-improved outgoing scalar weight to similarity form. -/
private theorem incomingFirstWeight {u v s t : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    |u|^(s+1)*|v|^(-s)*|u/v|^t = |u| *|u/v|^(s+t) := by
  have hu0 := abs_pos.mpr hu
  have hv0 := abs_pos.mpr hv
  have hEq : |u/v|^s = |u|^s*|v|^(-s) := by
    rw [abs_div,Real.div_rpow hu0.le hv0.le,Real.rpow_neg hv0.le,div_eq_mul_inv]
  rw [Real.rpow_add hu0,Real.rpow_one,Real.rpow_add (abs_pos.mpr (div_ne_zero hu hv)),hEq]
  ring

/-- Put the background, DB and I2 scalar rows into the weights read by
the incoming lapse transport. -/
private theorem incomingScalarRows
    {D : Set (ℝ × ℝ)} {phi phiE r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableWithinAt ℝ phi D p)
    (hfe : DifferentiableWithinAt ℝ phiE D p) {eps A B I E Ecap W N s t d : ℝ}
    (hu : p.1 ≠ 0) (hv : p.2 ≠ 0) (he : eps ∈ Icc (0:ℝ) 1)
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hE : 0 ≤ E) (hEc : E ≤ Ecap)
    (hW : 0 ≤ W) (heE : eps ≤ E) (hAN : A ≤ N) (hBN : B ≤ N)
    (hAIN : A+I*Ecap*W ≤ N)
    (hSW : (r p)^2*|p.1/p.2|^(s+t) ≤ W)
    (hbu : |partialU D phi p| ≤ A/|p.1|)
    (hbv : |partialV D phi p| ≤ A*|p.1*p.2|^(-1/2:ℝ))
    (hdu : |partialU D (scalarDifference phi phiE eps) p| ≤ B*eps*|p.1|^d)
    (hdv : |partialV D (scalarDifference phi phiE eps) p| ≤
       B*eps*(|p.1|^(s+1)*|p.2|^(-s)*|p.1/p.2|^t+|p.1|^d))
    (hiv : |partialV D (scalarDifference phi phiE eps) p| ≤
       I*E*(r p)^2*(|p.1|^(s-1/2+t)*|p.2|^(-s-1/2-t))) :
    |partialU D phi p| ≤ N/|p.1| ∧
    |partialV D phi p| ≤ N*|p.1|^(-1/2:ℝ)*|p.2|^(-1/2:ℝ) ∧
    |partialV D phiE p| ≤ N*|p.1|^(-1/2:ℝ)*|p.2|^(-1/2:ℝ) ∧
    |partialU D (scalarDifference phi phiE eps) p| ≤ N*E*|p.1|^d ∧
    |partialV D (scalarDifference phi phiE eps) p| ≤
      N*E*(|p.1| *|p.1/p.2|^(s+t)+|p.1|^d) := by
  let V := |p.1|^(-1/2:ℝ)*|p.2|^(-1/2:ℝ)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hU0 := abs_pos.mpr hu
  have hV0 := abs_pos.mpr hv
  have hsV : |p.1*p.2|^(-1/2:ℝ) = V := by dsimp [V]; rw [abs_mul,Real.mul_rpow hU0.le hV0.le]
  have hsZ : |p.1|^(s-1/2+t)*|p.2|^(-s-1/2-t) = |p.1/p.2|^(s+t)*V := by
    dsimp only [V]
    rw [show s-1/2+t = s+t+(-1/2:ℝ) by ring,show -s-1/2-t = -(s+t)+(-1/2:ℝ) by ring,
      Real.rpow_add hU0,Real.rpow_add hV0,abs_div,Real.div_rpow hU0.le hV0.le,
      Real.rpow_neg hV0.le,div_eq_mul_inv]
    ring
  have hδ : |partialV D (scalarDifference phi phiE eps) p| ≤
      I*E*((r p)^2*|p.1/p.2|^(s+t))*V :=
    hiv.trans_eq (by rw [hsZ]; ring)
  rw [hsV] at hbv
  have hPhiE := incomingScalarFirstMajorant hD hf hfe he hI hE hEc
    (show 0 ≤ (r p)^2*|p.1/p.2|^(s+t) by positivity) hW hV hSW hδ hbv
  have factored : N*V = N*|p.1|^(-1/2:ℝ)*|p.2|^(-1/2:ℝ) := by dsimp [V]; ring
  rw [incomingFirstWeight (s := s) (t := t) hu hv] at hdv
  have hBE := mul_le_mul hBN heE he.1 (hB.trans hBN)
  exact ⟨hbu.trans (div_le_div_of_nonneg_right hAN hU0.le),
    (hbv.trans (mul_le_mul_of_nonneg_right hAN hV)).trans_eq factored,
    (hPhiE.trans (mul_le_mul_of_nonneg_right hAIN hV)).trans_eq factored,
    hdu.trans (mul_le_mul_of_nonneg_right hBE (by positivity)),
    hdv.trans (mul_le_mul_of_nonneg_right hBE (by positivity))⟩

/-- Replace the similarity integration factor by its uniform upper bound. -/
private theorem incomingRadiusUniformConstant
    {N Ecap E U a L Nn Y : ℝ}
    (hN : 0 ≤ N) (hEc : 0 ≤ Ecap) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (ha : a < 1) (hn : 0 ≤ Nn) (hmargin : 1/(1-a) ≤ Nn) :
    let P := 7*N^2+(N^2+|L| /2*N)*Nn
    let Q := N+(1+Ecap)*P
    let Kp := 7*N^2+(N^2+|L| /2*N)/(1-a)
    let Qp := N+(1+Ecap)*Kp
    Y ≤ (|L| /2)*(Qp+3*Qp^2+Qp^3)*E*U/(1-a) →
    Y ≤ ((|L| /2)*(Q+3*Q^2+Q^3)*Nn)*E*U := by
  intro P Q Kp Qp H
  have hKa : Kp ≤ P := by
    dsimp only [Kp,P]
    rw [div_eq_mul_inv]
    gcongr
    simpa only [one_div] using hmargin
  have hQa : Qp ≤ Q := by dsimp only [Qp,Q]; gcongr
  have ha0 := sub_pos.mpr ha
  have hQp : 0 ≤ Qp := by dsimp [Qp,Kp]; positivity
  have hQ : 0 ≤ Q := hQp.trans hQa
  apply H.trans
  have H1 : (|L| /2)*(Qp+3*Qp^2+Qp^3)*E*U ≤
      (|L| /2)*(Q+3*Q^2+Q^3)*E*U := by gcongr
  calc
    _ ≤ ((|L| /2)*(Q+3*Q^2+Q^3)*E*U)/(1-a) :=
      div_le_div_of_nonneg_right H1 ha0.le
    _ ≤ ((|L| /2)*(Q+3*Q^2+Q^3)*E*U)*Nn := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hmargin) (by positivity)
    _ = _ := by ring

private theorem incomingRadiusSourceRows {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ N > 0, ∃ C2 > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let d := 1+(c^2*(c^2+1))/(2*c^2)-c^2*(c^2+1)-4*theta
      let a := c^2+theta
      let E := eps*theta⁻¹
      D ⊆ S.domain ∧
      (∀ t : ℝ, (t,t) ∈ D → UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t) ∧
      D ⊆ closure (interior D) ∧
      ∀ p ∈ D, p.2 < 0 ∧ |p.1| ≤ 1 ∧
        (∀ t ∈ Ioo p.1 p.2,
          let q : ℝ × ℝ := (p.1,t)
          let dr := radiusDifference S.radius S.radiusEps
          0 ≤ S.radius q ∧ S.radius q ≤ |p.1| ∧
          |S.OmegaSq q| ≤ N*|p.1/t|^(c^2) ∧ |S.OmegaEpsSq q| ≤ N*|p.1/t|^(c^2) ∧
          |S.OmegaEpsSq q-S.OmegaSq q| ≤ N*E*|p.1/t|^a ∧ |partialU D S.radiusEps q| ≤ 1 ∧
          |dr q| ≤ N*E*(S.radius q)^2*|p.1| ∧
          |partialU D dr q| ≤ N*E*S.radius q*|p.1| ∧
          |partialU D (fun z => Real.log (S.OmegaSq z)) q| ≤ N/|p.1|) ∧
        (∀ t ∈ Ioo p.1 p.2,
          let q : ℝ × ℝ := (p.1,t)
          let f := scalarDifference S.phi S.phiEps eps
          |partialU D S.phi q| ≤ N/|p.1| ∧
          |partialV D S.phi q| ≤ N*|p.1|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) ∧
          |partialV D S.phiEps q| ≤ N*|p.1|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) ∧
          |partialU D f q| ≤ N*E*|p.1|^d ∧
          |partialV D f q| ≤ N*E*(|p.1| *|p.1/t|^a+|p.1|^d)) := by
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨A,hA,UA,hUA,_,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨UI,hUI,eI,heI,I,hI,C2,hC2,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  let U := min UK (min UB (min UM (min UA (min UI UO))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eK (min eB (min eM (min eI (min (1/16:ℝ) eP))))
  let Ecap := theta⁻¹
  let N := A+B+K+M+I*Ecap*W
  have ht0 := ht.1
  have hA0 := zero_le_one.trans hA
  have hN : 0 < N := by dsimp [N,Ecap]; positivity
  have hEc : 0 ≤ Ecap := by dsimp [Ecap]; positivity
  have he16' : e ≤ 1/16 := by simp [e,min_le_iff]
  refine ⟨N,hN,C2,hC2,U,
    lt_min hUK (lt_min hUB (lt_min hUM (lt_min hUA (lt_min hUI hUO.1)))),
    e,lt_min heK (lt_min heB (lt_min heM (lt_min heI (lt_min (by norm_num)
      (by dsimp [eP]; positivity))))),he16',?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D d a E

  have Huc : U ≤ UK ∧ U ≤ UB ∧ U ≤ UM ∧ U ≤ UA ∧ U ≤ UI ∧ U ≤ UO := by
    simp [U,min_le_iff]
  obtain ⟨hUK',hUB',hUM',hUA',hUI',hUO'⟩ := Huc
  have Hec : e ≤ eK ∧ e ≤ eB ∧ e ≤ eM ∧ e ≤ eI ∧ e ≤ 1/16 ∧ e ≤ eP := by
    simp [e,min_le_iff]
  obtain ⟨heK',heB',heM',heI',he16',heP'⟩ := Hec
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hepos := he.1
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have heone : eps ≤ 1 := he16.trans (by norm_num)
  have hU1 : U ≤ 1 := hUO'.trans (hUO.2.trans (by norm_num))
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 hepos.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 hepos he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP'))
  have hsE := S.solutionEps
  have hO := HO c hc uIn (liftU hUO') eps (liftE he16')
  have hreg (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
  have hcenter (t : ℝ) (h : t ∈ Icc uIn (uEps eps)) : (t,t) ∈ D := by
    change (t,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨h.1,h.2,le_rfl,(hO.2.1 t h).le⟩
  have hdiag (t : ℝ) (h : (t,t) ∈ D) :
      UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t :=
    (uniqueDiffOn_Icc hO.1 t ⟨(hreg _ h).1,(hreg _ h).2.1⟩).mono (fun z hz => hcenter z hz)
  have hpi (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ closure (interior D) := by
    change q ∈ closure (interior S.domainEps)
    rw [hdomE]
    exact hO.2.2 (hreg q hq)
  have hE : 0 ≤ E := mul_nonneg hepos.le hEc
  have hEbound : E ≤ Ecap := mul_le_of_le_one_left hEc heone
  have ht4 : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  have hma := Prio7.rr63Dc2_subcriticalSourceMargin hn hc ht4
  have heta : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
  have ht1 : theta ≤ 1 := by linarith only [heta,sq_nonneg c]
  have heE : eps ≤ E := by
    exact le_mul_of_one_le_right hepos.le ((one_le_inv₀ ht0).mpr ht1)
  have Hp := HK c hc uIn (liftU hUK') eps (liftE heK') S hdomB hdomE hdB hdE
  have Hd := HB c hc uIn (liftU hUB') eps (liftE heB') S hdomB hdomE hdB hdE
  have Hm := HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE
  have Ha := HA U e hUA' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB
  have Hi := HI c hc uIn (liftU hUI') hsmall eps (liftE heI') S hdomB hdomE hdB hdE
  have hAN : A ≤ N := by
    dsimp only [N]
    linarith only [hB,hK,hM,show 0 ≤ I*Ecap*W by positivity]
  have hBN : B ≤ N := by
    dsimp only [N]
    linarith only [hA0,hK,hM,show 0 ≤ I*Ecap*W by positivity]
  have hKN : K ≤ N := by
    dsimp only [N]
    linarith only [hA0,hB,hM,show 0 ≤ I*Ecap*W by positivity]
  have hMN : M ≤ N := by
    dsimp only [N]
    linarith only [hA0,hB,hK,show 0 ≤ I*Ecap*W by positivity]
  refine ⟨hsub,hdiag,hpi,?_⟩
  intro p hp
  have hpR := hreg p hp
  have hseg (t : ℝ) (h : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,h.1,h.2.trans hpR.2.2.2⟩
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hpu := hpR.2.1.trans_lt (uEps_neg hepos)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have hUp : |p.1| ≤ 1 := by rw [abs_of_neg hpu]; linarith only [hpR.1,hu1]
  refine ⟨hpv,hUp,?_,?_⟩
  · intro t ht'
    have hq := hseg t ⟨ht'.1.le,ht'.2.le⟩
    obtain ⟨_,_,_,_,hr,hrU,_,_,_,_,ho,_,hl⟩ := Ha _ hq
    obtain ⟨_,_,_,hRU,hOe,hOD,_,_,_⟩ := Hm _ hq
    obtain ⟨_,_,_,hDru,hDr⟩ := Hp _ hq
    have hRu : |partialU D S.radiusEps (p.1,t)| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hRU.2],by linarith only [hRU.1]⟩
    refine ⟨hr,hrU,ho.trans ?_,hOe.trans ?_,hOD.trans ?_,hRu,hDr.trans ?_,hDru.trans ?_,hl.trans ?_⟩
    all_goals gcongr
  · intro t ht'
    have hq := hseg t ⟨ht'.1.le,ht'.2.le⟩
    let q : ℝ × ℝ := (p.1,t)
    have qr := hreg q hq
    have htv := ht'.2.trans hpv
    have hsmallW := HW c eps uIn a hc (le_add_of_nonneg_right ht0.le) hma.1.le
      hepos he16 hu1 q qr (S.radius q) (Ha q hq).2.2.2.2.1 (Ha q hq).2.2.2.2.2.1
    have hpow : 0 ≤ 2-a*(a+1) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hma.1.le) (show 0 ≤ a+2 by dsimp [a]; positivity)]
    have hSW : (S.radius q)^2*|p.1/t|^a ≤ W := hsmallW.trans
      (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) (huAbs.trans hU1) hpow))
    have hAIN : A+I*Ecap*W ≤ N := by dsimp only [N]; linarith only [hB,hK,hM]
    have HDv : |partialV D (scalarDifference S.phi S.phiEps eps) q| ≤
        I*E*(S.radius q)^2*(|q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)) :=
      (Hi q hq).2.2.1.trans_eq (by dsimp only [E,Ecap]; ring)
    exact incomingScalarRows (hsE.2.1 q hq)
      (hsB.2.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hsE.2.2.2.2.1.differentiableOn (by norm_num) q hq)
      (s := c^2) (t := theta) (d := d) hpu.ne htv.ne ⟨hepos.le,heone⟩
      hB.le hI.le hE hEbound hW.le heE hAN hBN hAIN hSW
      (Ha q hq).1 (Ha q hq).2.1 (Hd q hq).2.1 (Hd q hq).2.2.1 HDv

/-- RR-63-DC2 §5.2: the incoming radius second difference follows on
the prescribed solution at the I2 threshold. The non-improved DB first
jets and the absolute lapse comparison supply the centre-to-point
incoming lapse and radius transport. -/
theorem rr63Dc2_sourceIncomingRadius {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ C2 > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D,
        |partialU D (partialU D (radiusDifference S.radius S.radiusEps)) p| ≤
          C*eps*theta⁻¹*|p.1| := by
  obtain ⟨N,hN,C2,hC2,U,hU,e,he,he16,Hrows⟩ := incomingRadiusSourceRows hn hL ht
  let Ecap := theta⁻¹
  let P := 7*N^2+(N^2+|L| /2*N)*(4*(n:ℝ))
  let Q := N+(1+Ecap)*P
  let C := 1+(|L| /2)*(Q+3*Q^2+Q^3)*(4*(n:ℝ))
  have ht0 := ht.1
  refine ⟨C,by dsimp [C,Q,P,Ecap]; positivity,C2,hC2,U,hU,e,he,?_⟩
  intro c hc uIn hu hsmall eps heps S hdomB hdomE hdB hdE D p hp
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  obtain ⟨hsub,hdiag,hpi,Hrows⟩ := Hrows c hc uIn hu hsmall eps heps S hdomB hdomE hdB hdE
  obtain ⟨hpv,hUp,hBasic,hScalar⟩ := Hrows p hp
  let a := c^2+theta
  let d := 1+(c^2*(c^2+1))/(2*c^2)-c^2*(c^2+1)-4*theta
  let E := eps*Ecap
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have ht4 : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  have hma := Prio7.rr63Dc2_subcriticalSourceMargin hn hc ht4
  have heta : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
  have hd0 : 0 ≤ d := by
    have hcn : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    rw [show d = (1-c^2)*(3+2*c^2)/2-4*theta by dsimp [d]; field_simp [hcn]; ring]
    nlinarith only [heta,hc1,mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg c)]
  have ht1 : theta ≤ 1 := by linarith only [heta,sq_nonneg c]
  have heone : eps ≤ 1 := (heps.2.le.trans ((min_le_left _ _).trans he16)).trans (by norm_num)
  have hEc : 0 ≤ Ecap := by dsimp [Ecap]; positivity
  have hE : 0 ≤ E := mul_nonneg heps.1.le hEc
  have hEbound : E ≤ Ecap := mul_le_of_le_one_left hEc heone
  have heE : eps ≤ E := le_mul_of_one_le_right heps.1.le ((one_le_inv₀ ht0).mpr ht1)
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hdD := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two S.solution)
    hdB hsub hsE.2.1
  have hseg (t : ℝ) (h : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,h.1,h.2.trans hpR.2.2.2⟩
  have H := Prio7.rr63Dc2_incomingRadiusFromScalarBounds hsB hsE hdD hdE
    hdiag hpi hpR.2.2.1 hpv hUp (d := d) (a := a) (s := c^2) (B := N)
    (by linarith only [hd0]) hma.1 (le_add_of_nonneg_right ht0.le)
    hE hEc hEbound hN.le heps.1.le heone heE hseg hBasic hScalar
  have H' := incomingRadiusUniformConstant hN.le hEc hE (abs_nonneg p.1)
    hma.1 (show 0 ≤ 4*(n:ℝ) by positivity) hma.2 H
  simp only [Prod.mk.eta] at H'
  apply H'.trans
  change (|L| /2)*(Q+3*Q^2+Q^3)*(4*(n:ℝ))*E*|p.1| ≤ _
  dsimp only [C,E,Ecap]
  nlinarith only [show 0 ≤ eps*theta⁻¹*|p.1| by positivity]

end CriticalCollapse.RrChainB
