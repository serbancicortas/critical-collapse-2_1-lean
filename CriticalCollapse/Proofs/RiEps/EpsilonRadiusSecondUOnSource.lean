module

public import CriticalCollapse.Proofs.RiEps.IncomingLapseOnSource
public import CriticalCollapse.Proofs.RiEps.PowerTransport
public import CriticalCollapse.Proofs.RiEps.CentreGeometry
public import CriticalCollapse.Proofs.RiEps.LapsePureJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211 Rrx294

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2, U2(b) input):
the absolute second incoming radius jet is bounded on the actual
epsilon region by integrating the radius equation from the centre. -/
theorem rieDU_epsilonRadiusSecondU_onSource {n : ℕ} {L theta : ℝ}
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
        |partialU D (partialU D S.radiusEps) p| ≤ C*|p.1| := by
  obtain ⟨K,hK,C2,hC2,UK,hUK,eK,heK,HK⟩ := rieDU_incomingLapse_onSource hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_centreGeometry hn hL
  let U := min UK (min UM (min UA UO))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eK (min eM eP)
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let B := 1+M+M*(A+K)+|L/2|
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hA0 := zero_le_one.trans hA
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C,hC,H⟩ := radius_secondU_weighted B x hB hx0 hx1
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heK.2
  have heP' : e ≤ eP := by simp [e,min_le_iff]
  refine ⟨C,hC,C2,hC2,U,lt_min hUK (lt_min hUM (lt_min hUA hUO.1)),
    e,⟨lt_min heK.1 (lt_min heM (by dsimp [eP]; positivity)),he16'⟩,?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hUA' : U ≤ UA := by simp [U,min_le_iff]
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hUA'.trans hUA1]
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP'))
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have Hgeo := HO c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE he16')
  rw [← hdomE] at Hgeo
  obtain ⟨hcl,hdiagDiff⟩ := Hgeo
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce
    (hpR.2.1.trans_lt (uEps_neg he.1)))
  have hseg (t : ℝ) (htm : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,htm.1,htm.2.trans hpR.2.2.2⟩
  have Hm := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hdomB hdomE hdB hdE
  have Ha := HA U e hUA' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB
  have Hk := HK c hc uIn (liftU (min_le_left _ _)) hsmall eps (liftE (min_le_left _ _))
    S hdomB hdomE hdB hdE
  have hdiag := hseg p.1 ⟨le_rfl,hpR.2.2.1⟩
  have hrz := (hdE.1 _ hdiag).2.mpr rfl
  have hlower := (Prio7.r63b5_radiusFromOutgoing hsE.2.1
    (hsE.2.2.2.1.of_le (by norm_num)) hpR.2.2.1 hseg hrz
    (fun t hm => (Hm _ (hseg t hm)).2.2.1)).1
  have hL0 : |L/2| ≤ B := by
    dsimp only [B]; linarith only [hM,show 0 ≤ M*(A+K) by positivity]
  have hM0 : M ≤ B := by
    dsimp only [B]; linarith only [abs_nonneg (L/2),show 0 ≤ M*(A+K) by positivity]
  have hMA : M*(A+K) ≤ B := by dsimp only [B]; linarith only [hM,abs_nonneg (L/2)]
  have hB1 : (1:ℝ) ≤ B := by
    dsimp only [B]; linarith only [hM,abs_nonneg (L/2),show 0 ≤ M*(A+K) by positivity]
  have hZ := H hsE hcl hL0 hpR.2.2.1 hpv hseg
    (radius_secondU_centre (LocRi191.gtContU_solution_two hsE) hdE hdiagDiff hcl hdiag)
    (by simpa only [div_eq_mul_inv, mul_comm, one_mul] using hlower)
    (by
      intro t hm
      let q : ℝ × ℝ := (p.1,t)
      have hq := hseg t hm
      have hu0 : p.1 < 0 := hpR.2.2.1.trans_lt hpv
      have hv0 : t < 0 := hm.2.trans_lt hpv
      have hqX : |q.1/q.2| = -p.1/(-t) := by rw [abs_div,abs_of_neg hu0,abs_of_neg hv0]
      have hm' := Hm q hq
      have huPos := neg_pos.mpr hu0
      have hvPos := neg_pos.mpr hv0
      have hr0 := (hdE.1 q hq).1
      have hrU : S.radiusEps q ≤ -p.1 := by
        have hr := (Prio7.r63b5_radiusFromOutgoing hsE.2.1
          (hsE.2.2.2.1.of_le (by norm_num)) hm.1
          (fun s hs => hseg s ⟨hs.1,hs.2.trans hm.2⟩) hrz
          (fun s hs => (Hm _ (hseg s ⟨hs.1,hs.2.trans hm.2⟩)).2.2.1)).2
        dsimp [q]
        linarith only [hr,hv0,hu0]
      have eo := (squaredLapse_pureU_jets hsE.2.1 (hsE.2.2.1.of_le (by norm_num))
        hsE.2.2.2.2.2.1 hq).1
      have eSub := partialU_sub (hsE.2.1 q hq)
        ((hsE.2.2.1.log (fun z hz => (hsE.2.2.2.2.2.1 z hz).ne')).differentiableOn (by norm_num) q hq)
        ((hsB.2.2.1.log (fun z hz => (hsB.2.2.2.2.2.1 z hz).ne')).differentiableOn (by norm_num) q hq)
      have Hk' := Hk q hq
      rw [eSub] at Hk'
      have hLe : |partialU D (fun z => Real.log (S.OmegaEpsSq z)) q| ≤ (A+K)/|q.1| := by
        have hbase := (Ha q hq).2.2.2.2.2.2.2.2.2.2.2.2
        calc
          _ ≤ |partialU D (fun z => Real.log (S.OmegaEpsSq z)) q -
                partialU D (fun z => Real.log (S.OmegaSq z)) q| +
                |partialU D (fun z => Real.log (S.OmegaSq z)) q| := by
            simpa only [sub_add_cancel] using abs_add_le
              (partialU D (fun z => Real.log (S.OmegaEpsSq z)) q -
                partialU D (fun z => Real.log (S.OmegaSq z)) q)
              (partialU D (fun z => Real.log (S.OmegaSq z)) q)
          _ ≤ K*eps/|q.1|+A/|q.1| := add_le_add Hk' hbase
          _ ≤ K*1/|q.1|+A/|q.1| := by gcongr <;> linarith only [he16]
          _ = _ := by ring
      have hOm := hm'.2.2.2.2.1
      rw [hqX,hc] at hOm
      refine ⟨hr0,hrU,hOm.trans (by gcongr),?_,?_⟩
      · rw [eo,abs_mul]
        calc
          _ ≤ (M*(-p.1/(-t))^x)*((A+K)/|q.1|) := by gcongr
          _ = (M*(A+K))*(-p.1/(-t))^x/(-p.1) := by
            rw [show |q.1| = -p.1 from abs_of_neg hu0]; ring
          _ ≤ _ := by gcongr
      · change |partialU D S.radiusEps q| ≤ B
        have hru := hm'.2.2.2.1
        rw [abs_of_nonpos (by linarith only [hru.1] : partialU D S.radiusEps q ≤ 0)]
        exact hru.2.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hB1))
  calc
    _ ≤ C*(-p.1) := by
      simpa only [Prod.mk.eta] using hZ.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
    _ = _ := by rw [abs_of_neg (hpR.2.2.1.trans_lt hpv)]

end CriticalCollapse.RiEps
