module

public import CriticalCollapse.Proofs.RrChainB.DC2IncomingRadius
public import CriticalCollapse.Proofs.Prio7.SourceSecondScalar
public import CriticalCollapse.Proofs.Prio7.MixedThird

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- RR-63-DC2 (RR-63D-C2 §§3, 5): all six commuted difference rows
on the prescribed family with the inherited I2 absorption threshold.
The mixed third scalar derivative uses the non-improved incoming jet. -/
theorem rr63Dc2_sourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ C2 > 0, ∃ U > 0, ∃ e > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let f := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      ∀ p ∈ D,
        |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
          C*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) ∧
        |partialV D (partialV D f) p| ≤
          C*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
        |partialU D (partialV D (partialV D f)) p| ≤
          C*eps*theta⁻¹^2*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) ∧
        |partialU D (partialV D f) p| ≤
          C*eps*theta⁻¹*S.radius p*|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) ∧
        |partialU D (partialV D (partialV D dr)) p| ≤ C*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) ∧
        |partialU D (partialU D dr) p| ≤ C*eps*theta⁻¹*|p.1| := by
  intro theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one hden).2 (by linarith only [hnR]))
  have hInv := (one_le_inv₀ ht0).mpr ht1
  obtain ⟨A,hA,TA,hTA,UA,hUA,eA,heA,HA⟩ := Prio7.rr63Dc2_sourceForcingMixedAndRadius hn hL heta
  obtain ⟨B,hB,TB,hTB,UB,hUB,eB,heB,HB⟩ := Prio7.rr63Dc2_sourceSecondScalar hn hL heta
  obtain ⟨R,hR,TR,hTR,UR,hUR,eR,heR,HR⟩ := rr63Dc2_sourceIncomingRadius hn hL ht
  obtain ⟨I,hI,eI,heI,D1,hD1,TI,hTI,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨D0,hD0,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨UJ,hUJ,_,HJ⟩ := rr63Dc2J_fullAdmissibleRange hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  let U := min UA (min UB (min UR (min I (min UD (min UM (min UO UJ))))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eA (min eB (min eR (min eI (min eD (min eM (min (1/16:ℝ) eP))))))
  let T := max TA (max TB (max TR TI))
  let N := A+B+D1+D0
  let C := N+R+(3/2)*(5+M*W+M)*N
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,T,hTA.trans_le (le_max_left _ _),U,
    lt_min hUA (lt_min hUB (lt_min hUR (lt_min hI (lt_min hUD (lt_min hUM (lt_min hUO.1 hUJ)))))),
    e,lt_min heA (lt_min heB (lt_min heR (lt_min heI (lt_min heD
      (lt_min heM (lt_min (by norm_num) (by dsimp [eP]; positivity))))))),?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D f dr p hp
  have hhU : U ≤ UA ∧ U ≤ UB ∧ U ≤ UR ∧ U ≤ I ∧ U ≤ UD ∧ U ≤ UM ∧ U ≤ UO ∧ U ≤ UJ := by
    simp [U,min_le_iff]
  obtain ⟨hUA',hUB',hUR',hUI',hUD',hUM',hUO',hUJ'⟩ := hhU
  have hhE : e ≤ eA ∧ e ≤ eB ∧ e ≤ eR ∧ e ≤ eI ∧ e ≤ eD ∧ e ≤ eM ∧ e ≤ 1/16 ∧ e ≤ eP := by
    simp [e,min_le_iff]
  obtain ⟨heA',heB',heR',heI',heD',heM',he16',heP'⟩ := hhE
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have reduceT {Z : ℝ} (hz : 0 < Z) (h : Z ≤ T) : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hepos := he.1
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have hu1 : -1 ≤ uIn := by
    have H := hUO'.trans hUO.2
    linarith only [hu.1,H]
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
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hu0 := hpR.2.1.trans_lt (uEps_neg hepos)
  have hv0 := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hu0)
  have huAbs := abs_pos.mpr hu0.ne
  have hvAbs := abs_pos.mpr hv0.ne
  have H0 := HA c hc uIn (liftU hUA') (reduceT hTA (le_max_left _ _))
    eps (liftE heA') S hdomB hdomE hdB hdE p hp
  have H2 := HB c hc uIn (liftU hUB') (reduceT hTB ((le_max_left _ _).trans (le_max_right _ _)))
    eps (liftE heB') S hdomB hdomE hdB hdE p hp
  have HR2 := HR c hc uIn (liftU hUR')
    (reduceT hTR ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    eps (liftE heR') S hdomB hdomE hdB hdE p hp
  have H1 := HI c hc uIn (liftU hUI')
    (reduceT hTI ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    eps (liftE heI') S hdomB hdomE hdB hdE p hp
  have hD := (HD c hc uIn (liftU hUD') eps (liftE heD') S hdomB hdomE hdB hdE p hp).2.1
  obtain ⟨hComp,_,hRV,hRU,_,_,_,hRVU,_,hRVV,hrU⟩ :=
    HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE p hp
  have hr := (hdB.1 p (hsub hp)).1
  have hAN : A ≤ N := by dsimp [N]; linarith only [hB,hD1,hD0]
  have hBN : B ≤ N := by dsimp [N]; linarith only [hA,hD1,hD0]
  have hIN : D1 ≤ N := by dsimp [N]; linarith only [hA,hB,hD0]
  have hDN : D0 ≤ N := by dsimp [N]; linarith only [hA,hB,hD1]
  have hTail : 0 ≤ (3/2)*(5+M*W+M)*N := by positivity
  have hNC : N ≤ C := by dsimp only [C]; linarith only [hR,hTail]
  have hRC : R ≤ C := by dsimp only [C]; linarith only [hN,hTail]
  refine ⟨H0.1.trans (by gcongr; exact hAN.trans hNC),H2.trans (by gcongr; exact hBN.trans hNC),
    ?_,H0.2.1.trans (by gcongr; exact hAN.trans hNC),
    H0.2.2.trans (by gcongr; exact hAN.trans hNC),HR2.trans (by gcongr)⟩
  by_cases hdiag : p.1 = p.2
  · have HJ' := HJ e c uIn eps hc (liftU hUJ') he S.OmegaSq S.radius S.phi
      S.OmegaEpsSq S.radiusEps S.phiEps (hdomB ▸ S.solution) (hdomB ▸ hdB)
      (hdomE ▸ S.solutionEps) (hdomE ▸ hdE)
    rw [← hdomE] at HJ'
    obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := HJ'.2 p.1 ⟨hpR.1,hpR.2.1⟩
    have hz := hjet 1 2 (by norm_num)
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at hz
    rw [show p = (p.1,p.1) from Prod.ext rfl hdiag.symm,hz,abs_zero]
    positivity
  · have hr0 : 0 < S.radius p := by
      apply lt_of_le_of_ne hr
      exact Ne.symm (fun hz => hdiag ((hdB.1 p (hsub hp)).2.mp hz))
    let X := |p.1/p.2|
    let Z := |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)
    let Y := |p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta)
    let d := 1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta
    let E := eps*theta⁻¹^2
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hE' : eps*theta⁻¹ ≤ E := by
      dsimp only [E]
      have H := mul_le_mul_of_nonneg_right hInv (show 0 ≤ theta⁻¹ by positivity)
      exact mul_le_mul_of_nonneg_left (by simpa only [one_mul,pow_two] using H) hepos.le
    have heE : eps ≤ E := (le_mul_of_one_le_right hepos.le hInv).trans hE'
    have hX : 1 ≤ X := by
      dsimp [X]
      rw [abs_div,le_div_iff₀ hvAbs,one_mul,abs_of_neg hu0,abs_of_neg hv0]
      exact neg_le_neg hpR.2.2.1
    have hY : Y = |p.2|⁻¹*X^(c^2+theta) := by
      dsimp only [Y,X]
      rw [show -c^2-1-theta = -(c^2+theta)-1 by ring]
      exact (Prio7.rr63Dc2_similarityWeightIdentities (s := c^2+theta) hu0.ne hv0.ne).2.2.2
    have hZ : Z = |p.2|⁻¹*X^(c^2-1/2+theta) := by
      dsimp only [Z,X]
      rw [show -c^2-1/2-theta = -(c^2-1/2+theta)-1 by ring]
      exact (Prio7.rr63Dc2_similarityWeightIdentities (s := c^2-1/2+theta) hu0.ne hv0.ne).2.2.2
    have hZY : Z ≤ Y := by
      rw [hZ,hY]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)
    have hU : |p.1| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [hpR.1,hu1]
    have hd : 0 ≤ d := by
      have hcn : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
      have H : d = (1-c^2)*(3+2*c^2)/2-4*theta := by dsimp [d]; field_simp [hcn]; ring
      rw [H]
      exact (Prio7.rr63Dc2_incomingSourceExponents hn hc heta).2.2.1
    have hH : |p.1| *|p.1|^d ≤ 1 := by
      exact (mul_le_mul hU (Real.rpow_le_one huAbs.le hU hd) (by positivity) zero_le_one).trans_eq (by ring)
    have hw : (S.radius p)^2*X^(c^2) ≤ W := by
      have h := HW c eps uIn hc hepos he16 hu1 p hpR (S.radius p) hr hrU
      exact h.trans (mul_le_of_le_one_right hW.le
        (Real.rpow_le_one (abs_nonneg _) (by rw [abs_of_neg hu.2]; linarith only [hu1])
          (by nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)])))
    have hRV' : |partialV D S.radiusEps p| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hRV.1],hRV.2.trans (by norm_num)⟩
    have hRU' : |partialU D S.radiusEps p| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hRU.2],by linarith only [hRU.1]⟩
    have hXeq : X = |p.1| *|p.2|⁻¹ := by dsimp only [X]; rw [abs_div,div_eq_mul_inv]
    have hRVV' : |partialV D (partialV D S.radiusEps) p| ≤ M*S.radius p*|p.1| *Y := by
      apply hRVV.trans
      apply le_of_eq
      have hpow : X^(c^2+1+theta) = X*X^(c^2+theta) := by
        rw [show c^2+1+theta = 1+(c^2+theta) by ring,Real.rpow_add (zero_lt_one.trans_le hX),Real.rpow_one]
      rw [hpow,hY]
      calc
        _ = M*S.radius p*X*X^(c^2+theta) := by ring
        _ = _ := by nth_rw 1 [hXeq]; ring
    have hcl : p ∈ closure (interior D) := by
      change p ∈ closure (interior S.domainEps)
      rw [hdomE]
      exact (HO c hc uIn (liftU hUO') eps (liftE he16')).2.2 hpR
    have hfV : |partialV D f p| ≤ D1*(eps*theta⁻¹)*(S.radius p)^2*Z :=
      H1.2.2.1.trans_eq (by ring)
    have hFv : |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
        A*(eps*theta⁻¹)*S.radius p*Y := by
      have H : |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
        A*eps*theta⁻¹*S.radius p/|p.2| *X^(c^2+theta) := H0.1
      exact H.trans_eq (by rw [hY,div_eq_mul_inv]; ring)
    have hfUV : |partialU D (partialV D f) p| ≤ A*(eps*theta⁻¹)*S.radius p*Z := by
      have H : |partialU D (partialV D f) p| ≤
        A*eps*theta⁻¹*S.radius p*|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) := H0.2.1
      exact H.trans_eq (by dsimp only [Z]; ring)
    have hfVV : |partialV D (partialV D f) p| ≤ B*E*S.radius p*Y := by
      have H : |partialV D (partialV D f) p| ≤
        B*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) := H2
      exact H.trans_eq (by dsimp only [E,Y]; ring)
    have H := Prio7.rr63Dc2_scalarThirdBound hsB hsE (eps := eps) hp hcl hr0 hComp
      huAbs.le (Real.rpow_nonneg (abs_nonneg _) d) (Real.rpow_nonneg (abs_nonneg _) (c^2))
      hE (show 0 ≤ Z by dsimp [Z]; positivity) (show 0 ≤ Y by dsimp [Y]; positivity)
      hN hM.le hW.le hZY hw hH hRV' hRU' hRVU hRVV'
      (hfV.trans (by gcongr))
      (hD.trans (by change D0*eps*|p.1|^d ≤ _; gcongr))
      (hFv.trans (by gcongr))
      (hfUV.trans (by gcongr))
      (hfVV.trans (by gcongr))
    apply H.trans
    calc
      _ ≤ C*E*Y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hN,hR]) hE)
        (by dsimp [Y]; positivity)
      _ = _ := by dsimp only [E,Y]; ring

end CriticalCollapse.RrChainB
