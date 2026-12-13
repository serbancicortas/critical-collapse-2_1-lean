module

public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric
public import CriticalCollapse.Proofs.Prio7.IncomingRadiusRecovery

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211 Rrx294

/-- The scaled background scalar and the I2 outgoing difference yield
the epsilon outgoing scalar weight used in the incoming lapse equation. -/
private theorem incomingScalarFirstMajorant
    {D : Set (ℝ × ℝ)} {phi phiE : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D q) (hf : DifferentiableWithinAt ℝ phi D q)
    (hfe : DifferentiableWithinAt ℝ phiE D q) {eps A I E Ecap M W V : ℝ}
    (he : eps ∈ Icc (0:ℝ) 1) (hI : 0 ≤ I) (hE : 0 ≤ E)
    (hEc : E ≤ Ecap) (hM : 0 ≤ M) (hV : 0 ≤ V) (hMW : M ≤ W)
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
  have hIEcap : 0 ≤ I*Ecap := mul_nonneg hI (hE.trans hEc)
  have h' : I*E*M*V ≤ I*Ecap*W*V :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hEc hI) hMW hM hIEcap) hV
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

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 1): the incoming
log-lapse difference is obtained on the prescribed developments by
integrating the scalar-product forcing from the regular centre.
The complete DB and I2 estimates fix the source rows. -/
theorem rieDU_incomingLapse_onSource {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ C2 > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D,
        |partialU D (fun q => Real.log (S.OmegaEpsSq q) - Real.log (S.OmegaSq q)) p| ≤
          C*eps/|p.1| := by
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨A,hA,UA,hUA,_,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨UI,hUI,eI,heI,I,hI,C2,hC2,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  let U := min UB (min UM (min UA (min UI UO)))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eB (min eM (min eI (min (1/16:ℝ) eP)))
  let Ecap := theta⁻¹
  let N := A+B+M+I*Ecap*W
  let P := 7*N^2+(N^2+|L| /2*N)*(4*(n:ℝ))
  let C := (1+P)*Ecap
  have ht0 := ht.1
  have hA0 := zero_le_one.trans hA
  have hN : 0 ≤ N := by dsimp [N,Ecap]; positivity
  have hEc : 0 ≤ Ecap := by dsimp [Ecap]; positivity
  refine ⟨C,by dsimp only [C]; positivity,C2,hC2,U,
    lt_min hUB (lt_min hUM (lt_min hUA (lt_min hUI hUO.1))),
    e,⟨lt_min heB (lt_min heM (lt_min heI (lt_min (by norm_num)
      (by dsimp [eP]; positivity)))), by simp [e,min_le_iff]⟩,?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D p hp
  have Huc : U ≤ UB ∧ U ≤ UM ∧ U ≤ UA ∧ U ≤ UI ∧ U ≤ UO := by
    simp [U,min_le_iff]
  obtain ⟨hUB',hUM',hUA',hUI',hUO'⟩ := Huc
  have Hec : e ≤ eB ∧ e ≤ eM ∧ e ≤ eI ∧ e ≤ 1/16 ∧ e ≤ eP := by
    simp [e,min_le_iff]
  obtain ⟨heB',heM',heI',he16',heP'⟩ := Hec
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
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hdD := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two S.solution)
    hdB hsub hsE.2.1
  have hO := HO c hc uIn (liftU hUO') eps (liftE he16')
  have hreg (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
  have hpR := hreg p hp
  have hpi (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ closure (interior D) := by
    change q ∈ closure (interior S.domainEps)
    rw [hdomE]
    exact hO.2.2 (hreg q hq)
  have hseg (t : ℝ) (h : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,h.1,h.2.trans hpR.2.2.2⟩
  let d := 1+(c^2*(c^2+1))/(2*c^2)-c^2*(c^2+1)-4*theta
  let a := c^2+theta
  let E := eps*Ecap
  have hE : 0 ≤ E := mul_nonneg hepos.le hEc
  have hEbound : E ≤ Ecap := mul_le_of_le_one_left hEc heone
  have ht4 : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  have hma := Prio7.rr63Dc2_subcriticalSourceMargin hn hc ht4
  have heta : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
  have hd0 : 0 ≤ d := by
    have hcn : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    have H : d = (1-c^2)*(3+2*c^2)/2-4*theta := by dsimp [d]; field_simp [hcn]; ring
    rw [H]
    nlinarith only [heta,hc1,mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg c)]
  have ht1 : theta ≤ 1 := by linarith only [heta,sq_nonneg c]
  have heE : eps ≤ E := by
    exact le_mul_of_one_le_right hepos.le ((one_le_inv₀ ht0).mpr ht1)
  have Hd := HB c hc uIn (liftU hUB') eps (liftE heB') S hdomB hdomE hdB hdE
  have Hm := HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE
  have Ha := HA U e hUA' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB
  have Hi := HI c hc uIn (liftU hUI') hsmall eps (liftE heI') S hdomB hdomE hdB hdE
  have hAN : A ≤ N := by
    dsimp only [N]
    linarith only [hB,hM,show 0 ≤ I*Ecap*W by positivity]
  have hBN : B ≤ N := by
    dsimp only [N]
    linarith only [hA0,hM,show 0 ≤ I*Ecap*W by positivity]
  have hMN : M ≤ N := by
    dsimp only [N]
    linarith only [hA0,hB,show 0 ≤ I*Ecap*W by positivity]
  have hpu := hpR.2.1.trans_lt (uEps_neg hepos)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have hUp : |p.1| ≤ 1 := by rw [abs_of_neg hpu]; linarith only [hpR.1,hu1]
  have H := Prio7.rr63Dc2_incomingLapseBoundOnSegment hsB hsE hdD hdE
    hpR.2.2.1 hpv hUp (d := d) (a := a) (B := N)
    (by linarith only [hd0]) hma.1 hE hN hepos.le heone heE hseg
    (fun t h => hpi _ (hseg t ⟨h.1.le,h.2.le⟩))
    (by
      intro t ht'
      have hq := hseg t ⟨ht'.1.le,ht'.2.le⟩
      let q : ℝ × ℝ := (p.1,t)
      have qr := hreg q hq
      have htv := ht'.2.trans hpv
      have hAbsU := abs_pos.mpr hpu.ne
      have hAbsV := abs_pos.mpr htv.ne
      let V := |p.1|^(-1/2:ℝ)*|t|^(-1/2:ℝ)
      have hV : 0 ≤ V := by dsimp [V]; positivity
      have hsV : |q.1*q.2|^(-1/2:ℝ) = V := by
        dsimp [q,V]
        rw [abs_mul,Real.mul_rpow hAbsU.le hAbsV.le]
      have hsZ : |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta) =
          |p.1/t|^a*V := by
        dsimp [q,V,a]
        have h1 : c^2-1/2+theta = c^2+theta+(-1/2:ℝ) := by ring
        have h2 : -c^2-1/2-theta = -(c^2+theta)+(-1/2:ℝ) := by ring
        rw [h1,h2,Real.rpow_add hAbsU,Real.rpow_add hAbsV,abs_div,
          Real.div_rpow hAbsU.le hAbsV.le,Real.rpow_neg hAbsV.le,div_eq_mul_inv]
        ring
      have hsmallW := HW c eps uIn a hc (le_add_of_nonneg_right ht0.le) hma.1.le
        hepos he16 hu1 q qr (S.radius q) (Ha q hq).2.2.2.2.1 (Ha q hq).2.2.2.2.2.1
      have hpow : 0 ≤ 2-a*(a+1) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hma.1.le) (show 0 ≤ a+2 by dsimp [a]; positivity)]
      have hSW : (S.radius q)^2*|p.1/t|^a ≤ W := hsmallW.trans
        (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) (huAbs.trans hU1) hpow))
      have HDv := (Hi q hq).2.2.1
      change |partialV D (scalarDifference S.phi S.phiEps eps) q| ≤
        I*eps*theta⁻¹*(S.radius q)^2*(|q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)) at HDv
      rw [hsZ] at HDv
      have Hbv := (Ha q hq).2.1
      rw [hsV] at Hbv
      have hPhiE := incomingScalarFirstMajorant (hsE.2.1 q hq)
        (hsB.2.2.2.2.1.differentiableOn (by norm_num) q hq)
        (hsE.2.2.2.2.1.differentiableOn (by norm_num) q hq)
        ⟨hepos.le,heone⟩ hI.le hE hEbound
        (show 0 ≤ (S.radius q)^2*|p.1/t|^a by positivity) hV hSW
        (HDv.trans_eq (by dsimp [E,Ecap]; ring)) Hbv
      have hPhiEN : |partialV D S.phiEps q| ≤ N*V := hPhiE.trans (by
        apply mul_le_mul_of_nonneg_right _ hV
        dsimp only [N]
        linarith only [hB,hM])
      have hVform : |q.1|^(c^2+1)*|q.2|^(-c^2)*|q.1/q.2|^theta =
          |p.1| *|p.1/t|^a := incomingFirstWeight hpu.ne htv.ne
      have HDv0 := (Hd q hq).2.2.1
      change |partialV D (scalarDifference S.phi S.phiEps eps) q| ≤
        B*eps*(|q.1|^(c^2+1)*|q.2|^(-c^2)*|q.1/q.2|^theta+|q.1|^d) at HDv0
      rw [hVform] at HDv0
      change |partialU D S.phi q| ≤ N/|p.1| ∧
        |partialV D S.phi q| ≤ N*|p.1|^(-1/2:ℝ)*|t|^(-1/2:ℝ) ∧
        |partialV D S.phiEps q| ≤ N*|p.1|^(-1/2:ℝ)*|t|^(-1/2:ℝ) ∧
        |partialU D (scalarDifference S.phi S.phiEps eps) q| ≤ N*E*|p.1|^d ∧
        |partialV D (scalarDifference S.phi S.phiEps eps) q| ≤ N*E*(|p.1| *|p.1/t|^a+|p.1|^d) ∧
        |S.OmegaEpsSq q-S.OmegaSq q| ≤ N*E*|p.1/t|^a
      have factored : N*V = N*|p.1|^(-1/2:ℝ)*|t|^(-1/2:ℝ) := by dsimp [V]; ring
      refine ⟨(Ha q hq).1.trans (by gcongr),(Hbv.trans (by rw [← factored]; gcongr)),
        hPhiEN.trans_eq factored,
        (Hd q hq).2.1.trans (by change B*eps*|p.1|^d ≤ _; gcongr),
        HDv0.trans (by change B*eps*(|p.1| *|p.1/t|^a+|p.1|^d) ≤ _; gcongr),
        (Hm q hq).2.2.2.2.2.1.trans (by change M*eps*|p.1/t|^a ≤ _; gcongr)⟩)
  let K := 7*N^2+(N^2+|L| /2*N)/(1-a)
  have hKP : K ≤ P := by
    dsimp only [K,P]
    rw [div_eq_mul_inv]
    gcongr
    simpa only [one_div] using hma.2
  have hP' : K ≤ 1+P := hKP.trans (by linarith)
  have hLog : partialU D (fun q => Real.log (S.OmegaEpsSq q) - Real.log (S.OmegaSq q)) p =
      partialU D (fun q => Real.log (S.OmegaEpsSq q)) p -
        partialU D (fun q => Real.log (S.OmegaSq q)) p :=
    partialU_sub (hsE.2.1 p hp)
      ((hsE.2.2.1.log (fun q hq => (hsE.2.2.2.2.2.1 q hq).ne')).differentiableOn
        (by norm_num) p hp)
      ((hsB.2.2.1.log (fun q hq => (hsB.2.2.2.2.2.1 q hq).ne')).differentiableOn
        (by norm_num) p hp)
  rw [hLog]
  calc
    _ ≤ K*E/|p.1| := by simpa only [Prod.mk.eta,K] using H
    _ ≤ (1+P)*E/|p.1| := by gcongr
    _ = C*eps/|p.1| := by dsimp [C,E]; ring

end CriticalCollapse.RiEps
