module

public import CriticalCollapse.Proofs.RiEps.SecondScalarDifferenceOnSource
public import CriticalCollapse.Proofs.RiEps.DifferenceLapseOnRegion

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211 Rrx294

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): centre transport
of the second incoming log-lapse jet for each source parameter. -/
private theorem secondLapseDifferenceForParameter {n : ℕ} {L eta c : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1)
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ))) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ C2 > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D,
        |partialU D (partialU D
            (fun q => Real.log (S.OmegaEpsSq q)-Real.log (S.OmegaSq q))) p| ≤
          C*eps*theta⁻¹^2/|p.1|^2*|p.1/p.2|^theta := by
  intro theta
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one (by positivity)).2 (by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hnR]))
  have ht4 : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨I,hI,eI,heI,F,hF,TI,hTI,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨J,hJ,TJ,hTJ,UJ,hUJ,eJ,heJ,HJ⟩ := rieDU_secondScalar_onSource hn hL heta
  obtain ⟨K,hK,TK,hTK,UK,hUK,eK,heK,HK⟩ := rieDU_incomingLapse_onSource hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  have hpar := rr63Dc2I2_backgroundParameter (Λ := L) hn hc
  obtain ⟨US,hUS,S0,hS0,HS⟩ := background_secondU_registered hn hL hpar
  obtain ⟨UT,hUT,T0,hT0,HT⟩ := background_scalar_mixed_registered hn hL hpar
  let N := 1+(A+K)+B+M+J+S0+(T0+A+F*theta⁻¹*W)+F*W+|L/2|
  have hA0 := zero_le_one.trans hA
  have hFW : 0 ≤ F*W := by positivity
  have hFWT : 0 ≤ F*theta⁻¹*W := by positivity
  have hL0 := abs_nonneg (L/2)
  have hN : 1 ≤ N := by dsimp only [N]; linarith only [hA0,hK,hB,hM,hJ,hS0,hT0,hFW,hFWT,hL0]
  have hAN : A ≤ N := by dsimp only [N]; linarith only [hA0,hK,hB,hM,hJ,hS0,hT0,hFW,hFWT,hL0]
  have hBN : B ≤ N := by dsimp only [N]; linarith only [hA0,hK,hM,hJ,hS0,hT0,hFW,hFWT,hL0]
  have hMN : M ≤ N := by dsimp only [N]; linarith only [hA0,hK,hB,hJ,hS0,hT0,hFW,hFWT,hL0]
  have hJN : J ≤ N := by dsimp only [N]; linarith only [hA0,hK,hB,hM,hS0,hT0,hFW,hFWT,hL0]
  have hKN : K ≤ N := by dsimp only [N]; linarith only [hA0,hB,hM,hJ,hS0,hT0,hFW,hFWT,hL0]
  have hSN : S0 ≤ N := by dsimp only [N]; linarith only [hA0,hK,hB,hM,hJ,hT0,hFW,hFWT,hL0]
  have hTN : T0 ≤ N := by dsimp only [N]; linarith only [hA0,hK,hB,hM,hJ,hS0,hFW,hFWT,hL0]
  have hWN : F*W ≤ N := by dsimp only [N]; linarith only [hA0,hK,hB,hM,hJ,hS0,hT0,hFWT,hL0]
  have hAN' : A+K ≤ N := by dsimp only [N]; linarith only [hA0,hB,hM,hJ,hS0,hT0,hFW,hFWT,hL0]
  have hAVN : A+F*theta⁻¹*W ≤ N := by
    dsimp only [N]; linarith only [hA0,hK,hB,hM,hJ,hS0,hT0,hFW,hL0]
  have hATN : T0+F*theta⁻¹*W ≤ N := by
    dsimp only [N]; linarith only [hA0,hK,hB,hM,hJ,hS0,hFW,hL0]
  have hLN : |L/2| ≤ N := by dsimp only [N]; linarith only [hA0,hK,hB,hM,hJ,hS0,hT0,hFW,hFWT]
  obtain ⟨C,hC,HL⟩ := lapseDifference_secondU_onEpsilonRegion N hN
  let U := min UA (min UB (min UM (min I (min UJ (min UK (min US (min UT UO)))))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eB (min eM (min eI (min eJ (min eK eP))))
  let C2 := max TI (max TJ TK)
  have he16' : e ≤ 1/16 := (show e ≤ eK by simp only [e,min_le_iff,le_refl,or_true,true_or]).trans heK.2
  have heP' : e ≤ eP := by simp only [e,min_le_iff,le_refl,or_true,true_or]
  refine ⟨C,hC,C2,hTI.trans_le (le_max_left _ _),U,
    lt_min hUA (lt_min hUB (lt_min hUM
      (lt_min hI (lt_min hUJ (lt_min hUK (lt_min hUS.1 (lt_min hUT.1 hUO.1))))))),
    e,⟨lt_min heB (lt_min heM (lt_min heI (lt_min heJ.1
      (lt_min heK.1 (by dsimp [eP]; positivity))))),he16'⟩,?_⟩
  intro uIn hu hsmall eps he S hDB hDE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have liftThreshold {Z : ℝ} (hZ : 0 < Z) (h : Z ≤ C2) :
      |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUA1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have huAbs : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu1]
  have he16 := (he.2.trans_le ((min_le_left _ _).trans he16')).le
  have he0 : 0 ≤ eps := he.1.le
  have heone : eps ≤ 1 := he16.trans (by norm_num)
  have hediv : eps ≤ eps/theta :=
    (le_div_iff₀ ht0).2 (by nlinarith only [mul_nonneg he0 (sub_nonneg.mpr ht1)])
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he0 he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hDB,hDE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP'))
  have hsE := S.solutionEps
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hd := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two S.solution)
    hdB hsub hsE.2.1
  have Ha := HA U e (min_le_left _ _) he16' heP' c hc uIn hu eps he S hDB hDE hdB
  have Hb := HB c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or])) eps
    (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have Hm := HM c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hDB hDE hdB hdE
  have Hi := HI c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    (liftThreshold hTI (le_max_left _ _)) eps
    (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hDB hDE hdB hdE
  have Hj := HJ c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    (liftThreshold hTJ ((le_max_left _ _).trans (le_max_right _ _)))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hDB hDE hdB hdE
  have Hk := HK c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    (liftThreshold hTK ((le_max_right _ _).trans (le_max_right _ _)))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hDB hDE hdB hdE
  have cut {V : ℝ} (h : U ≤ V) : |uIn| ≤ V := by rw [abs_of_neg hu.2]; linarith only [hu.1,h]
  have Hs := HS uIn hu.2 (cut (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    S.OmegaSq S.radius S.phi (hDB ▸ S.solution) (hDB ▸ hdB)
  have Ht := HT uIn hu.2 (cut (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    S.OmegaSq S.radius S.phi (hDB ▸ S.solution) (hDB ▸ hdB)
  rw [← hDB] at Hs Ht
  have Hr := background_scaledIncomingJets_restrict hsub S.solution.2.1 hsE.2.1 S.solution.2.2.2.2.1 1
  let a := c^2+theta
  have ha := (Prio7.rr63Dc2_subcriticalSourceMargin hn hc ht4).1
  have hpow : 0 ≤ 2-a*(a+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ a+2 by dsimp [a]; positivity)]
  let d := 1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta
  have htd : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
  have hd0 : 0 ≤ d := by
    have hcn : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    have h : d = (1-c^2)*(3+2*c^2)/2-4*theta := by dsimp [d]; field_simp [hcn]; ring
    rw [h]
    nlinarith only [htd,hc1,mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg c)]
  let LE := fun q => Real.log (S.OmegaEpsSq q)
  let L0 := fun q => Real.log (S.OmegaSq q)
  let DL := fun q => LE q-L0 q
  let dp := scalarDifference S.phi S.phiEps eps
  have hrows (q : ℝ × ℝ) (hq : q ∈ D) :
      let u := |q.1|
      let X := |q.1/q.2|
      |partialU D (partialU D dp) q| ≤ N*(eps/theta)/u^2*X^(1/2:ℝ)*X^theta ∧
      |partialU D dp q| ≤ N*eps ∧
      |partialV D S.phiEps q| ≤ N/u*X^(1/2:ℝ) ∧
      |partialU D (partialV D S.phiEps) q| ≤ N/u^2*X^(1/2:ℝ) ∧
      |partialU D (partialU D S.phi) q| ≤ N/u^2*X^(1/2:ℝ) ∧
      |partialV D dp q| ≤ N*(eps/theta)/u*X^(1/2:ℝ)*X^theta ∧
      |partialU D S.phi q| ≤ N/u ∧
      |partialU D (partialV D dp) q| ≤ N*(eps/theta)/u^2*X^(1/2:ℝ)*X^theta ∧
      |partialV D S.phi q| ≤ N/u*X^(1/2:ℝ) ∧
      |partialU D (partialV D S.phi) q| ≤ N/u^2*X^(1/2:ℝ) ∧
      |partialU D LE q| ≤ N/u ∧ |partialU D DL q| ≤ N*eps/u ∧
      ∃ P : ℝ, P*u^2 ≤ N*X ∧
        |S.OmegaEpsSq q-S.OmegaSq q| ≤ N*(eps/theta)*P*X^theta ∧
        |S.OmegaSq q| ≤ N*P := by
    intro u X
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hq
    have hu0 := hqR.2.1.trans_lt (uEps_neg he.1)
    have hv0 := hqR.2.2.2.trans_lt (vCurveEps_neg c L eps q.1 hL hce hu0)
    have huP : 0 < u := abs_pos.mpr hu0.ne
    have hvP := abs_pos.mpr hv0.ne
    have huL : u ≤ 1 := by dsimp [u]; rw [abs_of_neg hu0]; linarith only [hqR.1,hu1]
    have hX : 1 ≤ X := by
      dsimp only [X]
      rw [abs_div,le_div_iff₀ hvP,one_mul,abs_of_neg hu0,abs_of_neg hv0]
      exact neg_le_neg hqR.2.2.1
    have hX0 := zero_lt_one.trans_le hX
    have hXT := Real.one_le_rpow hX ht0.le
    let Z := X^(1/2:ℝ)/u
    let T := X^(1/2:ℝ)/u^2
    have hZ : |q.1*q.2|^(-1/2:ℝ) = Z := by
      have hU : u^(-1/2:ℝ) = u^(1/2:ℝ)*u⁻¹ := by
        rw [← Real.rpow_neg_one u, ← Real.rpow_add huP]
        congr 1 <;> ring
      rw [abs_mul,Real.mul_rpow huP.le hvP.le]
      change u^(-1/2:ℝ)*|q.2|^(-1/2:ℝ) = _
      rw [hU,show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hvP.le]
      dsimp only [Z,X]
      rw [abs_div,Real.div_rpow huP.le hvP.le]
      simp only [div_eq_mul_inv]
      ring
    have hIZ : u^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta) = X^a*Z := by
      rw [← hZ]
      dsimp [a,X]
      rw [show c^2-1/2+theta = c^2+theta+(-1/2:ℝ) by ring,
        show -c^2-1/2-theta = -(c^2+theta)+(-1/2:ℝ) by ring,
        Real.rpow_add huP,Real.rpow_add hvP,abs_div,abs_mul,Real.mul_rpow huP.le hvP.le,
        Real.div_rpow huP.le hvP.le,Real.rpow_neg hvP.le,div_eq_mul_inv]
      ring
    obtain ⟨huB,hvB,_,_,hr0,hrU,_,_,_,_,hOB,_,hLB⟩ := Ha q hq
    have hsm := HW c eps uIn a hc (le_add_of_nonneg_right ht0.le) ha.le he.1 he16 hu1
      q hqR u huP.le le_rfl
    have hsmallW : u^2*X^a ≤ W := hsm.trans
      (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) huAbs hpow))
    have hWr : (S.radius q)^2*X^a ≤ W := (by gcongr : (S.radius q)^2*X^a ≤ u^2*X^a).trans hsmallW
    have hWru : S.radius q*u*X^a ≤ W := by
      refine le_trans ?_ hsmallW
      rw [pow_two]
      gcongr
    have hUUB : |partialU D (partialU D S.phi) q| ≤ S0*T := by
      have e := Hr.2.2.2.1 hq
      simp only [one_mul] at e
      rw [e]
      exact (Hs q (hsub hq)).1.trans_eq (by dsimp [T]; ring)
    have hUVB : |partialU D (partialV D S.phi) q| ≤ T0*T := by
      have e := Hr.2.2.1 hq
      simp only [one_mul] at e
      rw [e]
      exact (Ht q (hsub hq)).trans_eq (by dsimp [T]; ring)
    have hDvv := (Hi q hq).2.2.1
    have hDuv := (Hi q hq).2.2.2.2
    change |partialV D dp q| ≤ F*eps*theta⁻¹*(S.radius q)^2*
      (u^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)) at hDvv
    change |partialU D (partialV D dp) q| ≤ F*eps*theta⁻¹*S.radius q*
      (u^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)) at hDuv
    rw [hIZ] at hDvv hDuv
    have hDv : |partialV D dp q| ≤ (F*W)*(eps/theta)*Z := by
      calc
        _ ≤ F*(eps/theta)*((S.radius q)^2*X^a)*Z :=
          hDvv.trans_eq (by rw [div_eq_mul_inv eps]; ring)
        _ ≤ _ := (by gcongr : F*(eps/theta)*((S.radius q)^2*X^a)*Z ≤ F*(eps/theta)*W*Z).trans_eq (by ring)
    have hDuv' : |partialU D (partialV D dp) q| ≤ (F*W)*(eps/theta)*T := by
      calc
        _ ≤ F*(eps/theta)*(S.radius q*u*X^a)*T := hDuv.trans_eq (by
          dsimp [Z,T]; rw [div_eq_mul_inv eps]; field_simp)
        _ ≤ _ := (by gcongr : F*(eps/theta)*(S.radius q*u*X^a)*T ≤ F*(eps/theta)*W*T).trans_eq (by ring)
    have hScale0 : 0 ≤ 1-eps := sub_nonneg.mpr heone
    have hScale1 : 1-eps ≤ 1 := by linarith only [he0]
    have hInv : 0 ≤ theta⁻¹ := by positivity
    have hed : eps/theta ≤ theta⁻¹ := by rw [div_eq_mul_inv eps]; exact mul_le_of_le_one_left hInv heone
    have hjets := scalarDifference_lapse_jets hsE.2.1 hs.2.2.2.2.1 hsE.2.2.2.2.1 (eps := eps) hq
    have split {v b e A0 w : ℝ} (h : v = e-(1-eps)*b) (hb : |b| ≤ A0*w)
        (hv : |v| ≤ (F*W)*(eps/theta)*w) (hw : 0 ≤ w) :
        |e| ≤ (A0+F*theta⁻¹*W)*w := by
      have hEq : e = v+(1-eps)*b := by linarith only [h]
      rw [hEq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hScale0]
      have hM : |v| ≤ (F*W)*theta⁻¹*w := hv.trans (by gcongr)
      have hS := (mul_le_of_le_one_left (abs_nonneg b) hScale1).trans hb
      exact (add_le_add hM hS).trans_eq (by ring)
    rw [hZ] at hvB
    have hVeps := split hjets.2.1 hvB hDv (by dsimp [Z]; positivity)
    have hUVeps := split hjets.2.2.2 hUVB hDuv' (by dsimp [T]; positivity)
    have hDu : |partialU D dp q| ≤ N*eps :=
      (Hb q hq).2.1.trans ((mul_le_of_le_one_right (mul_nonneg hB.le he0)
        (Real.rpow_le_one huP.le huL hd0)).trans (by gcongr))
    have hDL := Hk q hq
    have hLogE := hsE.2.2.1.log (fun z hz => (hsE.2.2.2.2.2.1 z hz).ne')
    have hLog := hs.2.2.1.log (fun z hz => (hs.2.2.2.2.2.1 z hz).ne')
    have hdiff : partialU D DL q = partialU D LE q-partialU D L0 q :=
      partialU_sub (hsE.2.1 q hq) (hLogE.differentiableOn (by norm_num) q hq)
        (hLog.differentiableOn (by norm_num) q hq)
    have hLE : |partialU D LE q| ≤ (A+K)/u := by
      have H := abs_add_le (partialU D DL q) (partialU D L0 q)
      rw [hdiff,sub_add_cancel] at H
      calc
        _ ≤ |partialU D DL q|+|partialU D L0 q| := by rwa [hdiff]
        _ ≤ K*eps/u+A/u := add_le_add hDL hLB
        _ ≤ K*1/u+A/u := by gcongr
        _ = _ := by ring
    have hZpos : 0 ≤ Z := by dsimp [Z]; positivity
    have hTpos : 0 ≤ T := by dsimp [T]; positivity
    have hMdiff := (Hm q hq).2.2.2.2.2.1
    change |S.OmegaEpsSq q-S.OmegaSq q| ≤ M*eps*X^(c^2+theta) at hMdiff
    rw [Real.rpow_add hX0] at hMdiff
    have hDuu := Hj q hq
    change |partialU D (partialU D dp) q| ≤ J*eps*theta⁻¹/u^2*X^((1/2:ℝ)+theta) at hDuu
    rw [Real.rpow_add hX0] at hDuu
    refine ⟨hDuu.trans ?_,hDu,hVeps.trans ?_,hUVeps.trans ?_,hUUB.trans ?_,hDv.trans ?_,
      huB.trans (by gcongr),hDuv'.trans ?_,hvB.trans ?_,hUVB.trans ?_,
      hLE.trans (by gcongr),hDL.trans (by gcongr),X^(c^2),?_,?_,hOB.trans (by gcongr)⟩
    · have hWeight : 0 ≤ eps*theta⁻¹/u^2*(X^(1/2:ℝ)*X^theta) := by positivity
      calc
        _ ≤ N*eps*theta⁻¹/u^2*(X^(1/2:ℝ)*X^theta) := by
          convert mul_le_mul_of_nonneg_right hJN hWeight using 1 <;> ring
        _ = _ := by rw [div_eq_mul_inv eps]; ring
    · exact (mul_le_mul_of_nonneg_right hAVN hZpos).trans_eq (by dsimp [Z]; ring)
    · exact (mul_le_mul_of_nonneg_right hATN hTpos).trans_eq (by dsimp [T]; ring)
    · exact (mul_le_mul_of_nonneg_right hSN hTpos).trans_eq (by dsimp [T]; ring)
    · calc
        _ ≤ N*(eps/theta)*Z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hWN (div_nonneg he0 ht0.le)) (by dsimp [Z]; positivity)
        _ ≤ N*(eps/theta)*Z*X^theta := le_mul_of_one_le_right (by dsimp [Z]; positivity) hXT
        _ = _ := by dsimp [Z]; ring
    · calc
        _ ≤ N*(eps/theta)*T := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hWN (div_nonneg he0 ht0.le)) (by dsimp [T]; positivity)
        _ ≤ N*(eps/theta)*T*X^theta := le_mul_of_one_le_right (by dsimp [T]; positivity) hXT
        _ = _ := by dsimp [T]; ring
    · exact (mul_le_mul_of_nonneg_right hAN hZpos).trans_eq (by dsimp [Z]; ring)
    · exact (mul_le_mul_of_nonneg_right hTN hTpos).trans_eq (by dsimp [T]; ring)
    · exact (mul_le_mul (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX hc1.le)
        (pow_le_one₀ huP.le huL) (sq_nonneg _) hX0.le).trans
          (by rw [mul_one,mul_comm]; exact le_mul_of_one_le_right hX0.le hN)
    · exact hMdiff.trans ((by gcongr : M*eps*(X^(c^2)*X^theta) ≤
        N*(eps/theta)*(X^(c^2)*X^theta)).trans_eq (by ring))
  let E := regionIEps uIn (uEps eps) c L eps
  have heQ : D = E := hDE
  have hpR : p ∈ E := heQ ▸ hp
  have hpu := hpR.2.1.trans_lt (uEps_neg he.1)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have hUp : -p.1 ≤ 1 := by linarith only [hpR.1,hu1]
  have Horder := HO c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    eps (liftE he16')
  rw [heQ] at hrows ⊢
  have hd' : HasCenterData E (phiCenterLog c) S.OmegaSq S.radius S.phi := by
    dsimp only [E]
    rw [← hDE]
    exact hd
  have H := HL Horder.1 Horder.2.1 (hDE ▸ hs) (hDE ▸ hsE) hd' (hDE ▸ hdE)
    hc1.le hLN he0 heone ht0 ht1 (show (p.1,p.2) ∈ E from hpR) hpv hUp (by
      intro t ht'
      have hq : (p.1,t) ∈ E := ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
      have ht0' := ht'.2.trans_lt hpv
      simpa only [Prod.fst,Prod.snd,abs_div,abs_of_neg hpu,abs_of_neg ht0'] using hrows (p.1,t) hq)
  simpa only [Prod.mk.eta,abs_div,abs_of_neg hpu,abs_of_neg hpv] using H.1

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3): second incoming log-lapse difference on the prescribed
developments, at a common cutoff and constant for both signs of c. -/
theorem rieDU_secondLapse_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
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
        |partialU D (partialU D
            (fun q => Real.log (S.OmegaEpsSq q)-Real.log (S.OmegaSq q))) p| ≤
          C*eps*theta⁻¹^2/|p.1|^2*|p.1/p.2|^theta := by
  intro theta
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  let c0 := Real.sqrt x
  have hc0 : c0^2 = x := Real.sq_sqrt hx
  obtain ⟨P,hP,TP,hTP,UP,hUP,eP,heP,HP⟩ :=
    secondLapseDifferenceForParameter hn hL heta hc0
  obtain ⟨M,hM,TM,hTM,UM,hUM,eM,heM,HM⟩ :=
    secondLapseDifferenceForParameter hn hL heta
      (show (-c0)^2 = x by rw [neg_sq,hc0])
  let C := max P M
  let T := max TP TM
  let U := min UP UM
  let e := min eP eM
  refine ⟨C,hP.trans_le (le_max_left _ _),T,hTP.trans_le (le_max_left _ _),
    U,lt_min hUP hUM,e,⟨lt_min heP.1 heM.1,(min_le_left _ _).trans heP.2⟩,?_⟩
  intro c hc uIn hu hs eps he S hDB hDE hdB hdE D p hp
  have hsplit : c = c0 ∨ c = -c0 := by
    have hprod : (c-c0)*(c+c0) = 0 := by nlinarith only [show c^2 = x from hc,hc0]
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have liftT {Z : ℝ} (hz : 0 < Z) (h : Z ≤ T) :
      |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
    hs.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have ht : 0 < theta := div_pos heta.1 (by positivity)
  have he0 : 0 ≤ eps := he.1.le
  have hfactor : 0 ≤ eps*theta⁻¹^2/|p.1|^2*|p.1/p.2|^theta := by positivity
  have grow {Z : ℝ} (h : Z ≤ C) :
      Z*eps*theta⁻¹^2/|p.1|^2*|p.1/p.2|^theta ≤
      C*eps*theta⁻¹^2/|p.1|^2*|p.1/p.2|^theta := by
    convert mul_le_mul_of_nonneg_right h hfactor using 1 <;> ring
  rcases hsplit with rfl | rfl
  · exact (HP uIn (liftU (min_le_left _ _)) (liftT hTP (le_max_left _ _))
      eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE p hp).trans (grow (le_max_left _ _))
  · exact (HM uIn (liftU (min_le_right _ _)) (liftT hTM (le_max_right _ _))
      eps (liftE (min_le_right _ _)) S hDB hDE hdB hdE p hp).trans (grow (le_max_right _ _))

end CriticalCollapse.RiEps
