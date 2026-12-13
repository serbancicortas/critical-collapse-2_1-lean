module

public import CriticalCollapse.Proofs.RrChainB.DBSourceFirstScalar
public import CriticalCollapse.Proofs.Prio7.SourceOutgoingRadiusJets
public import CriticalCollapse.Proofs.Prio7.RadiusCommuted

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- RR-63-DB (RR-63D-64C1 §§1.1–1.5, 1.7a): D0, D1u, D1v,
both D2r clauses, Dl1, the commuted identity and I1 on every prescribed
solution in the source range. One constant precedes the source indices. -/
theorem rr63Db_sourceContract {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let f := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      let g := fun q => S.OmegaSq q/partialV D S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let dl := logarithmicGammaDifference g ge eps
      let a := relativeGamma g ge
      let b := relativeRadiusV D S.radius S.radiusEps
      let k := relativeRadius S.radius S.radiusEps
      let P := radiusDifferenceProduct D S.radius S.radiusEps g ge
      let alpha := c^2*(c^2+1)
      let δ := 1+alpha/(2*c^2)-alpha
      ∀ p ∈ D,
        |f p| ≤ C*eps*S.radius p*|p.1|^(δ-2*theta) ∧
        |partialU D f p| ≤ C*eps*|p.1|^(δ-4*theta) ∧
        |partialV D f p| ≤ C*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta +
          |p.1|^(δ-4*theta)) ∧
        |partialU D (partialV D dr) p| ≤ C*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta) ∧
        |partialV D (partialV D dr) p| ≤ C*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+1+theta) ∧
        |partialV D dl p| ≤ C*eps/|p.2| ∧
        (partialU D (partialV D (partialV D dr)) p -
          (L/2)*g p*S.radius p*(1+a p)*(1+k p)*partialV D (partialV D dr) p =
          (L/2)*(partialV D (fun q => S.OmegaSq q*S.radius q) p*P p+
            S.OmegaSq p*S.radius p*((1+b p)*(1+k p)*partialV D a p-
              (1+a p)*(1+k p)*b p*partialV D (partialV D S.radius) p/partialV D S.radius p+
              (1+a p)*(1+b p)*partialV D k p))) ∧
        |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤
          C*eps*theta⁻¹*(S.radius p)^2*(|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) := by
  obtain ⟨K,hK,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨B0,hB0,U0,hU0,e0,he0,H0⟩ := rr63Db_sourceD0 hn hL ht
  obtain ⟨B1,hB1,U1,hU1,e1,he1,H1⟩ := rr63Db_sourceFirstScalar hn hL ht
  obtain ⟨B2,hB2,U2,hU2,e2,he2,H2⟩ := Prio7.rr63Db_sourceOutgoingRadiusJets hn hL ht
  obtain ⟨BL,hBL,UL,hUL,eL,heL,HL⟩ := rr63Db_sourceLogJet hn hL ht
  obtain ⟨Q,hQ,UQ,hUQ,eQ,heQ,HQ⟩ := rr63Db_sourceMixedFromCBounds hn hL K theta hK.le ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : x = 1-1/(2*(n:ℝ)) := by dsimp [x]; field_simp
  have htX : theta ≤ (1-x)/20 := by rw [hx]; exact ht.2.trans_eq (by field_simp; ring)
  have hx1 : x < 1 := by rw [hx]; linarith only [show 0 < 1/(2*(n:ℝ)) by positivity]
  have htop : x+theta < 1 := by linarith only [htX,hx1]
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceForcingFromMixed hn hL Q theta hQ.le ht.1 htop
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let U := min UC (min U0 (min U1 (min U2 (min UL (min UQ (min UF UO))))))
  let e := min eC (min e0 (min e1 (min e2 (min eL (min eQ (min eF (min (1/16:ℝ) eP)))))))
  let C := B0+B1+B2+BL+Q+F
  refine ⟨C,by dsimp [C]; positivity,U,
    lt_min hUC (lt_min hU0 (lt_min hU1 (lt_min hU2 (lt_min hUL (lt_min hUQ (lt_min hUF hUO.1)))))),
    e,lt_min heC (lt_min he0 (lt_min he1 (lt_min he2 (lt_min heL
      (lt_min heQ (lt_min heF (lt_min (by norm_num) (by dsimp [eP]; positivity)))))))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D f dr g ge dl a b k P alpha δ p hp
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ico (-T) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {T : ℝ} (h : e ≤ T) : eps ∈ Ioo 0 (min T (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hU' : U ≤ UC ∧ U ≤ U0 ∧ U ≤ U1 ∧ U ≤ U2 ∧ U ≤ UL ∧ U ≤ UQ ∧ U ≤ UF ∧ U ≤ UO := by
    simp [U,min_le_iff]
  obtain ⟨hUC',hU0',hU1',hU2',hUL',hUQ',hUF',hUO'⟩ := hU'
  have he' : e ≤ eC ∧ e ≤ e0 ∧ e ≤ e1 ∧ e ≤ e2 ∧ e ≤ eL ∧ e ≤ eQ ∧ e ≤ eF ∧
      e ≤ 1/16 ∧ e ≤ eP := by simp [e,min_le_iff]
  obtain ⟨heC',he0',he1',he2',heL',heQ',heF',he16',heP'⟩ := he'
  have hu1 : -1 ≤ uIn := by
    have H := hUO'.trans hUO.2
    linarith only [hu.1,H]
  have hepos := he.1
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
  have hsB2 := LocRi191.gtContU_solution_two S.solution
  have hdD := LocRi191.hasCenterData_restrict hsB2 hdB hsub hsE.2.1
  have hCv : 0 < curveCoeffEps c L 0/4 := div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hRv := rrF1D_backgroundOutgoing hCv hL.le (hdomB ▸ S.solution) (hdomB ▸ hdB)
    p (hdomB ▸ hsub hp)
  have hRvD : 0 < partialV D S.radius p := by
    rw [Model2.partialV_subset hsub hsE.2.1 hp
      (S.solution.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))]
    simpa only [hdomB] using hRv
  have hRvE := rrF1D_epsilonOutgoing hL.le hce (uEps_neg he.1) S hdomE rfl hdE p hp
  have hO := HO c hc uIn (liftU hUO') eps (liftE he16')
  have hcl : p ∈ closure (interior D) := by
    change p ∈ closure (interior S.domainEps)
    rw [hdomE]
    exact hO.2.2 (hdomE ▸ hp)
  have hC := HC c hc uIn (liftU hUC') eps (liftE heC') S hdomB hdomE hdB hdE
  have hMix := HQ c uIn eps hc (liftU hUQ') (liftE heQ') S hdomB hdomE hdB hdE (by
    intro q hq
    have qr : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
    have huq : |q.1| ≤ 1 := by
      rw [abs_of_neg (qr.2.1.trans_lt (uEps_neg he.1))]
      linarith only [qr.1,hu1]
    have htheta : theta ≤ (1-c^2)/20 := by rw [hc]; exact htX
    have hpw : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
      nlinarith only [htheta,hc1,sq_nonneg (1-c^2)]
    obtain ⟨_,hlog,hv,_,hr⟩ := hC q hq
    exact ⟨hlog.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (abs_nonneg _) huq hpw)),hv,hr⟩)
  have h0 := H0 c hc uIn (liftU hU0') eps (liftE he0') S hdomB hdomE hdB hdE p hp
  have h1 := H1 c hc uIn (liftU hU1') eps (liftE he1') S hdomB hdomE hdB hdE p hp
  have h2 := H2 c hc uIn (liftU hU2') eps (liftE he2') S hdomB hdomE hdB hdE p hp
  have hL1 := HL c hc uIn (liftU hUL') eps (liftE heL') S hdomB hdomE hdB hdE p hp
  have hForce := HF c uIn eps hc (liftU hUF') (liftE heF') S hdomB hdomE hdB hdE hMix p hp
  have hr0 := (hdB.1 p (hsub hp)).1
  have ht0 := ht.1
  have grow (Z : ℝ) (hZ : Z ≤ C) : Z*eps ≤ C*eps := mul_le_mul_of_nonneg_right hZ he.1.le
  have hB0' := grow B0 (by dsimp [C]; linarith only [hB1,hB2,hBL,hQ,hF])
  have hB1' := grow B1 (by dsimp [C]; linarith only [hB0,hB2,hBL,hQ,hF])
  have hB2' := grow B2 (by dsimp [C]; linarith only [hB0,hB1,hBL,hQ,hF])
  have hBL' := grow BL (by dsimp [C]; linarith only [hB0,hB1,hB2,hQ,hF])
  have hQ' := grow Q (by dsimp [C]; linarith only [hB0,hB1,hB2,hBL,hF])
  have hF' := grow F (by dsimp [C]; linarith only [hB0,hB1,hB2,hBL,hQ])
  refine ⟨h0.trans ?_,h1.1.trans ?_,h1.2.trans ?_,(hMix p hp).trans ?_,h2.1.trans ?_,
    hL1.trans (div_le_div_of_nonneg_right hBL' (abs_nonneg _)),
    Prio7.rr63Db_radiusCommutedIdentity hsB hsE hdD hdE hp hcl hRvD.ne' hRvE.ne',
    hForce.trans ?_⟩
  all_goals gcongr

end CriticalCollapse.RrChainB
