module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapRadius
public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C1):
the actual epsilon triangle improves the outgoing-radius bootstrap and
supplies the two companion radius bounds. The logarithmic bootstrap
constant is one. Background gamma, radius geometry, the small weights
and the centre and cone data follow from the prescribed solution. -/
theorem rr63C_sourceRadiusBootstrap {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ M > 0, ∃ U > 0, ∃ eB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min eB (eps1 uIn)) →
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q/partialV D S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let dl := logarithmicGammaDifference g ge eps
      let dr := radiusDifference S.radius S.radiusEps
      ∀ p ∈ D,
      (∀ q ∈ deltaTriangle (uEps eps) p,
        |dl q| ≤ eps*|q.1|^(2-c^2*(c^2+1)-4*theta) ∧
        |partialV D dr q| ≤ M*eps*(S.radius q)^2*|q.1/q.2|^(c^2+theta)) →
      |partialV D dr p| ≤ (M/2)*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
      |partialU D dr p| ≤ (M/8)*eps*S.radius p*(|p.1|/(1-(c^2+theta))) ∧
      |dr p| ≤ M*eps*(S.radius p)^2*(|p.1|/(1-(c^2+theta))) ∧
      |partialU D dr p| ≤ (M/2)*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta) := by
  obtain ⟨B,hB,UG,hUG,hUG1,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨_,_,_,_,UB,hUB,_hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UR,hUR,_hUR1,HR⟩ := rr63Dc2I2_backgroundRadiusUpper hn hL
  obtain ⟨CS,hCS,HS⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨eW,heW,_heW16,HW⟩ := RrChainA.rrP_regionWidths hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  have hB0 := zero_le_one.trans hB
  obtain ⟨CG,hCG,HCG⟩ := rr63Db_gammaZeroFromLog B B 1 (4*Real.log 2) hB0 hB0 (by norm_num)
  let G := CG*theta⁻¹
  have hG : 0 ≤ G := mul_nonneg hCG.le (inv_pos.mpr ht.1).le
  obtain ⟨M,hM,HM⟩ := rr63C_radiusBootstrapStep (L := L) hB0 hG
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let a := d+theta
  let tau := 2-a*(a+1)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith only [hnR]
  have htn := (le_div_iff₀ (show 0 < 40*(n:ℝ) by positivity)).mp ht.2
  have hd0 : 0 < d := div_pos (by linarith only [hnR]) (by positivity)
  have hdprod : d*(2*(n:ℝ)) = 2*(n:ℝ)-1 := by dsimp [d]; field_simp
  have ha : a < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
    dsimp only [a]
    nlinarith only [hdprod,htn]
  have ha0 : 0 ≤ a := add_nonneg hd0.le ht.1.le
  have htau : 0 < tau := by
    dsimp only [tau]
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < a+2 by positivity)]
  have hloss : 0 ≤ 2-d*(d+1)-4*theta := by
    have H : 4*theta ≤ 1-d := by
      apply (mul_le_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
      nlinarith only [hdprod,htn]
    have H' := mul_nonneg (show 0 ≤ 1-d by dsimp [a] at ha; linarith only [ha,ht.1]) (by linarith : 0 ≤ d+1)
    nlinarith only [H,H']
  let Q₀ := 1+32*|L| *B+4*M
  obtain ⟨US,hUS,HUS⟩ := LocRi191.improveA3_small_rpow (Q₀*CS) tau
    (by dsimp [Q₀]; positivity) htau
  obtain ⟨UT,hUT,HUT⟩ := LocRi191.improveA3_small_rpow (Q₀/(1-a)) 2
    (by dsimp [Q₀]; positivity) (by norm_num)
  let U := min UG (min UB (min UR (min UO (min US UT))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let eB := min eW (min (1/16 : ℝ) eP)
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUG1
  have heB16 : eB ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  have heBP : eB ≤ eP := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨M,hM,U,lt_min hUG (lt_min hUB (lt_min hUR (lt_min hUO.1 (lt_min hUS hUT)))),
    eB,lt_min heW (lt_min (by norm_num) (by dsimp [eP]; positivity)),?_⟩
  intro c uIn eps hc hu he S hdomB hdomE hdB hdE D g ge dl dr p hp hboot
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hTail : U ≤ min UB (min UR (min UO (min US UT))) := min_le_right _ _
  have hTail' := hTail.trans (min_le_right UB (min UR (min UO (min US UT))))
  have hTail'' := hTail'.trans (min_le_right UR (min UO (min US UT)))
  have hTail''' := hTail''.trans (min_le_right UO (min US UT))
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have heW' : eps ≤ eW := ((he.2.trans_le (min_le_left _ _)).le).trans (min_le_left _ _)
  have he16 : eps ≤ 1/16 := ((he.2.trans_le (min_le_left _ _)).le).trans heB16
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have heP : eps ≤ eP := ((he.2.trans_le (min_le_left _ _)).le).trans heBP
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hcE : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have heps := uEps_neg he.1
  have hcommon : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 heP
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hv := hpR.2.2.2.trans_lt
    (vCurveEps_neg c L eps p.1 hL hcE (hpR.2.1.trans_lt heps))
  have hsub : deltaTriangle (uEps eps) p ⊆ D := by
    change deltaTriangle (uEps eps) p ⊆ S.domainEps
    rw [hdomE]
    exact rr63Dc2I2_triangleInRegion hcE heps hpR
  have hsB := S.solution
  have hdB' := hdB
  rw [hdomB] at hsB hdB'
  have hs2 : IsDoubleNullSolution 2 L
      (regionK (c^2) (curveCoeffEps c L 0/4) uIn) S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have hKc : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have HBG := HB c (curveCoeffEps c L 0/4) uIn (rr63Dc2I2_backgroundParameter hn hc)
    hu.2 (hcut.trans (hTail.trans (min_le_left _ _))) S.OmegaSq S.radius S.phi hs2 hdB'
  obtain ⟨_,hgpos,Hgamma⟩ := HG c uIn hc hu.2 (hcut.trans (min_le_left _ _))
    S.OmegaSq S.radius S.phi hsB hdB'
  rw [← hdomB] at hgpos Hgamma
  have Hrad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hKc hL.le hs2 hdB'
  have HRU := HR c uIn hc hu.2 (hcut.trans (hTail'.trans (min_le_left _ _)))
    S.OmegaSq S.radius S.phi hs2 hdB'
  have hposE := rr63Dc2I2_epsilonRadiusLower hL.le hKc hcE heps S hdomB hdomE rfl hdB hdE
  have horder := HO c hc uIn
    ⟨by linarith only [hu.1,hTail''.trans (min_le_left _ _)],hu.2⟩ eps
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le heB16)
      (he.2.trans_le (min_le_right _ _))⟩
  have hcenter (t : ℝ) (ht' : t ∈ Icc uIn (uEps eps)) : (t,t) ∈ D := by
    change (t,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨ht'.1,ht'.2,le_rfl,(horder.2.1 t ht').le⟩
  have hz := rr63Dc2I2_radiusDifferenceBoundary S hcommon hdB hdE horder.1 hcenter
  have hEgu := Prio7.rrF1D_sourceContract hn hL hc hU1 heB16 heBP
    uIn hu eps he S hdomB hdomE hdB hdE
  have hpV : partialV D dr (min p.2 (uEps eps),p.2) = 0 := by
    by_cases hle : p.2 ≤ uEps eps
    · rw [min_eq_left hle]
      exact (hz.1 p.2 ⟨hpR.1.trans hpR.2.2.1,hle⟩).2
    · rw [min_eq_right (not_le.mp hle).le]
      have hp' : (uEps eps,p.2) ∈ regionIEps uIn (uEps eps) c L eps :=
        hdomE ▸ hsub ⟨hpR.2.1,le_rfl,(not_le.mp hle).le,le_rfl⟩
      exact (hEgu.2 p.2 ⟨(not_le.mp hle).le,hp'.2.2.2⟩).2.2.2.1
  have hdr : ContDiffOn ℝ 3 dr D :=
    (S.solutionEps.2.2.2.1.of_le (by norm_num)).sub
      ((S.solution.2.2.2.1.of_le (by norm_num)).mono hcommon)
  let rv := partialV D S.radius
  let rvE := partialV D S.radiusEps
  have hrvEq (q : ℝ × ℝ) (hq : q ∈ D) : rv q = partialV S.domain S.radius q :=
    Model2.partialV_subset hcommon S.solutionEps.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hcommon hq))
  have hDrV (q : ℝ × ℝ) (hq : q ∈ D) : partialV D dr q = rvE q-rv q :=
    partialV_sub (S.solutionEps.2.1 q hq)
      (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) q hq)
      ((S.solution.2.2.2.1.differentiableOn (by norm_num)).mono hcommon q hq)
  have hz0 (q : ℝ × ℝ) (hq : q ∈ D) : dr (q.1,q.1) = 0 := by
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
    have hC := hcenter q.1 ⟨hqR.1,hqR.2.1⟩
    dsimp only [dr,radiusDifference]
    rw [(hdE.1 _ hC).2.mpr rfl,(hdB.1 _ (hcommon hC)).2.mpr rfl,sub_self]
  have hrad (q : ℝ × ℝ) (hq : q ∈ D) :
      0 ≤ S.radius q ∧ q.2-q.1 ≤ 4*S.radius q ∧
        (∀ z ∈ deltaTriangle (uEps eps) q, S.radius z ≤ S.radius q) :=
    Hrad q (hdomB ▸ hcommon hq)
  have hAb : a = c^2+theta := by dsimp [a,d]; rw [hc]
  let Qs := CS*|uIn|^tau
  let Qt := |uIn|^2/(1-a)
  let Q := Qs+Qt
  have hQs : 0 ≤ Qs := by dsimp [Qs]; positivity
  have hQt : 0 ≤ Qt := div_nonneg (sq_nonneg _) (sub_pos.mpr ha).le
  have hQS := HUS |uIn| ⟨abs_nonneg _,hcut.trans (hTail'''.trans (min_le_left _ _))⟩
  have hQT := HUT |uIn| ⟨abs_nonneg _,hcut.trans (hTail'''.trans (min_le_right _ _))⟩
  rw [Real.rpow_two] at hQT
  have hQtot : Q₀*Q ≤ 1 := by
    have H : Q₀*Q = Q₀*CS*|uIn|^tau+(Q₀/(1-a))*|uIn|^2 := by
      dsimp [Q,Qs,Qt]
      ring
    rw [H]
    linarith only [hQS,hQT]
  have hQsmall : 32*|L| *B*Q ≤ 1 := by
    refine le_trans ?_ hQtot
    exact mul_le_mul_of_nonneg_right (by dsimp [Q₀]; linarith only [hM]) (add_nonneg hQs hQt)
  have hQM : M*Q ≤ 1/4 := by
    have H := mul_le_mul_of_nonneg_right
      (show 4*M ≤ Q₀ by dsimp [Q₀]; nlinarith only [mul_nonneg (abs_nonneg L) hB0]) (add_nonneg hQs hQt)
    linarith only [H,hQtot]
  have hWeights (q : ℝ × ℝ) (hq : q ∈ D) :
      (S.radius q)^2*|q.1/q.2|^a ≤ Qs ∧ S.radius q*(|q.1|/(1-a)) ≤ Qt := by
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
    have hqu := hqR.2.1.trans_lt heps
    have hUq : |q.1| ≤ |uIn| := by
      rw [abs_of_neg hqu,abs_of_neg hu.2]
      exact neg_le_neg hqR.1
    have hRu := (HRU q (hdomB ▸ hcommon hq)).2
    refine ⟨?_,?_⟩
    · have H := HS c eps uIn a hc (by rw [hAb]; linarith only [ht.1])
        ha.le he.1 he16 hu1 q hqR (S.radius q) (hrad q hq).1 hRu
      exact H
    · apply (le_div_iff₀ (sub_pos.mpr ha)).2
      rw [mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
      exact (mul_le_mul hRu hUq (abs_nonneg _) (abs_nonneg _)).trans
        (by rw [pow_two]; gcongr)
  have hBgV (q : ℝ × ℝ) (hq : q ∈ D) : 1/4 ≤ rv q ∧ rv q ≤ 3/4 := by
    have H := (HBG.2.2.1.1 q (hdomB ▸ hcommon hq)).1
    rw [← hdomB] at H
    rw [hrvEq q hq]
    exact ⟨H.1,H.2.1⟩
  have hdisp (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) :
      |dr q| ≤ M*eps*(S.radius q)^2*(|q.1|/(1-a)) := by
    have hnested := rr63Dc2I2_triangleNested hq
    have hseg (t : ℝ) (ht' : t ∈ Icc q.1 q.2) : (q.1,t) ∈ deltaTriangle (uEps eps) q :=
      ⟨le_rfl,hq.2.1,ht'.1,ht'.2⟩
    exact rr63C_outgoingRadiusDisplacement S.solutionEps.2.1 (hdr.of_le (by norm_num))
      hq.2.2.1 (hq.2.2.2.trans_lt hv) ha (mul_nonneg hM.le he.1.le)
      (fun t ht' => hsub (hnested (hseg t ht'))) (hz0 q (hsub hq))
      (fun t ht' => ⟨(hrad _ (hsub (hnested (hseg t ht')))).1,
        (hrad q (hsub hq)).2.2 _ (hseg t ht')⟩)
      (fun t ht' => by rw [hAb]; exact (hboot _ (hnested (hseg t ht'))).2)
  have hdData (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) :
      dr q = S.radiusEps q-S.radius q ∧ partialV D dr q = rvE q-rv q ∧
      partialU D (partialV D dr) q =
        (L/2)*(ge q*rvE q*S.radiusEps q-g q*rv q*S.radius q) := by
    refine ⟨rfl,hDrV q (hsub hq),?_⟩
    have hqD := hsub hq
    have hrB : partialV D S.radius q ≠ 0 := (show 0 < rv q by linarith only [(hBgV q hqD).1]).ne'
    have hrE : partialV D S.radiusEps q ≠ 0 := (show 0 < rvE q by linarith only [(hposE q hqD).1]).ne'
    have hge : ge q*rvE q = S.OmegaEpsSq q := by dsimp [ge,rvE]; field_simp [hrE]
    have hg : g q*rv q = S.OmegaSq q := by dsimp [g,rv]; field_simp [hrB]
    rw [hge,hg]
    have hsd := Model2.isDoubleNullSolution_mono S.solution hcommon S.solutionEps.2.1
    have H : EqOn (partialV D dr) (fun q' => rvE q'-rv q') D := hDrV
    rw [partialU_congr H hqD,partialU_sub (S.solutionEps.2.1 q hqD)
      (differentiableWithinAt_partialV (S.solutionEps.2.2.2.1.of_le (by norm_num))
        S.solutionEps.2.1 hqD)
      (differentiableWithinAt_partialV (hsd.2.2.2.1.of_le (by norm_num)) S.solutionEps.2.1 hqD)]
    linarith only [(S.solutionEps.2.2.2.2.2.2 q hqD).2.1,(hsd.2.2.2.2.2.2 q hqD).2.1]
  have hUniform (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) :
      |rv q| ≤ 1 ∧ |rvE q| ≤ 1 ∧ |S.radiusEps q| ≤ 3*S.radius q ∧
      |g q| ≤ B*|q.1/q.2|^(c^2) ∧ |ge q-g q| ≤ G*eps*|q.1/q.2|^a := by
    have hqD := hsub hq
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hqD
    have ⟨hqu,hqv,_,_,hqu1,_,_,hwidth⟩ := HW c eps uIn hc he.1 heW' hu1 q hqR
    have hX : 1 ≤ |q.1/q.2| := by
      rw [abs_div,le_div_iff₀ (abs_pos.mpr hqv.ne),one_mul,abs_of_neg hqv,abs_of_neg hqu]
      exact neg_le_neg hqR.2.2.1
    have hrs := hBgV q hqD
    have hrEs := (hposE q hqD).1
    have hrvD : |rvE q-rv q| ≤ 1/4 := by
      rw [← hDrV q hqD]
      refine (hboot q hq).2.trans ?_
      rw [← hAb]
      calc
        _ ≤ M*1*((S.radius q)^2*|q.1/q.2|^a) := by
          have H := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left he1 hM.le)
            (show 0 ≤ (S.radius q)^2*|q.1/q.2|^a by positivity)
          convert H using 1
          ring
        _ ≤ M*Q := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            ((hWeights q hqD).1.trans (le_add_of_nonneg_right hQt)) hM.le
        _ ≤ _ := hQM
    have hrE : |S.radiusEps q| ≤ 3*S.radius q := by
      have hr := (hrad q hqD).1
      have hEq := (hdData q hq).1
      have hd := (le_abs_self (dr q)).trans (hdisp q hq)
      have hqw := (hWeights q hqD).2.trans (le_add_of_nonneg_left hQs)
      have hrE0 := (hdE.1 q hqD).1
      rw [abs_of_nonneg hrE0]
      have H₁ := mul_le_mul_of_nonneg_left hqw (show 0 ≤ M*eps*S.radius q by exact mul_nonneg (mul_nonneg hM.le he.1.le) hr)
      have H₂ := mul_le_mul_of_nonneg_right he1 (show 0 ≤ M*Q*S.radius q by exact mul_nonneg (mul_nonneg hM.le (add_nonneg hQs hQt)) hr)
      have H₃ := mul_le_mul_of_nonneg_right hQM hr
      nlinarith only [hd,hEq,H₁,H₂,H₃,hr]
    have hgl : g q = S.OmegaSq q/partialV S.domain S.radius q := by
      change S.OmegaSq q/rv q = _
      rw [hrvEq q hqD]
    obtain ⟨hG0,hG1,_⟩ := Hgamma q (hcommon hqD)
    change |S.OmegaSq q/partialV S.domain S.radius q| ≤ _ at hG0
    change |Real.log ((S.OmegaSq q/partialV S.domain S.radius q)/2)| ≤ _ at hG1
    rw [← hgl] at hG0 hG1
    have hLg : |dl q| ≤ eps := by
      refine (hboot q hq).1.trans ?_
      have Hloss : 0 ≤ 2-c^2*(c^2+1)-4*theta := by rw [hc]; exact hloss
      have H := Real.rpow_le_one (abs_nonneg q.1) hqu1 Hloss
      nlinarith only [mul_le_mul_of_nonneg_left H he.1.le]
    have hgq : 0 < g q := hgl ▸ hgpos q (hcommon hqD)
    have hgeq : 0 < ge q := div_pos (S.solutionEps.2.2.2.2.2.1 q hqD)
      (by linarith only [hrEs])
    have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one (by positivity)).2 (by linarith only [hnR]))
    have H := HCG (g q) (ge q) theta eps |q.1/q.2| (c^2) hgq hgeq ⟨ht.1,ht1⟩
      ⟨he.1.le,he1⟩ hX (by simpa only [abs_div] using hwidth) hG0 hG1 (by simpa only [one_mul,dl,logarithmicGammaDifference] using hLg)
    refine ⟨abs_le.mpr ⟨by linarith only [hrs.1],by linarith only [hrs.2]⟩,
      abs_le.mpr ⟨by linarith only [hrEs],by linarith only [hrs.2,(abs_le.mp hrvD).2]⟩,
      hrE,hG0,?_⟩
    rw [hAb]
    dsimp only [G]
    convert H using 1
    ring
  have hStep := HM S.solutionEps.2.1 hdr hpR.2.2.1 hv hpR.2.1
    he.1.le (sq_nonneg c) (by rw [hAb]; linarith only [ht.1]) ha (add_nonneg hQs hQt) hQsmall
    hsub (fun q hq => by
      rw [hdomE]
      exact horder.2.2 (hdomE ▸ hsub hq))
    (fun q hq => hrad q (hsub hq)) (fun q hq => hz0 q (hsub hq))
    (hz.1 p.1 ⟨hpR.1,hpR.2.1⟩).1 hpV hdData hUniform
    (fun q hq => by
      have hqv := hq.2.2.2.trans_lt hv
      have hX : 1 ≤ |q.1/q.2| := by
        rw [abs_div,le_div_iff₀ (abs_pos.mpr hqv.ne),one_mul,abs_of_neg hqv,
          abs_of_neg (hq.2.2.1.trans_lt hqv)]
        exact neg_le_neg hq.2.2.1
      have Hw := hWeights q (hsub hq)
      refine ⟨?_,Hw.2.trans (le_add_of_nonneg_left hQs)⟩
      have H := Real.rpow_le_rpow_of_exponent_le hX
        (show c^2 ≤ a by rw [hAb]; linarith only [ht.1])
      exact (mul_le_mul_of_nonneg_left H (sq_nonneg (S.radius q))).trans
        (Hw.1.trans (le_add_of_nonneg_right hQt)))
    (fun q hq => by rw [hAb]; exact (hboot q hq).2)
  rw [hAb] at hStep
  exact hStep

end CriticalCollapse.RrChainB
