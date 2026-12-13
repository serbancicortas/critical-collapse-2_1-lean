module

public import CriticalCollapse.Proofs.RiEps.DifferenceLapseMixed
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

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 2): the mixed
log-lapse difference on the actual epsilon region. The coefficient
and the cutoffs are uniform for the prescribed source developments. -/
theorem rieDU_mixedLapse_onSource {n : ℕ} {L theta : ℝ}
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
        |partialU D (partialV D
            (fun q => Real.log (S.OmegaEpsSq q) - Real.log (S.OmegaSq q))) p| ≤
          C*eps*theta⁻¹/(|p.1| *|p.2|)*|p.1/p.2|^theta := by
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
  let N := 1+A+B+M+I*Ecap*W+I*W+|L/2|
  have hA0 := zero_le_one.trans hA
  have ht0 := ht.1
  have hN : 0 ≤ N := by dsimp [N,Ecap]; positivity
  obtain ⟨C,hC,H⟩ := lapseDifference_mixed_weighted N hN
  have hEc : 0 ≤ Ecap := by dsimp [Ecap]; positivity
  refine ⟨C,hC,C2,hC2,U,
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
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  let d := 1+(c^2*(c^2+1))/(2*c^2)-c^2*(c^2+1)-4*theta
  let a := c^2+theta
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
  have Hd := HB c hc uIn (liftU hUB') eps (liftE heB') S hdomB hdomE hdB hdE
  have Hm := HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE
  have Ha := HA U e hUA' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB
  have Hi := HI c hc uIn (liftU hUI') hsmall eps (liftE heI') S hdomB hdomE hdB hdE
  have hIW : 0 ≤ I*W := by positivity
  have hAbs : 0 ≤ |L/2| := abs_nonneg _
  have hAN : A ≤ N := by
    dsimp only [N]
    linarith only [hB,hM,hIW,hAbs,show 0 ≤ I*Ecap*W by positivity]
  have hBN : B ≤ N := by
    dsimp only [N]
    linarith only [hA0,hM,hIW,hAbs,show 0 ≤ I*Ecap*W by positivity]
  have hMN : M ≤ N := by
    dsimp only [N]
    linarith only [hA0,hB,hIW,hAbs,show 0 ≤ I*Ecap*W by positivity]
  have hpu := hpR.2.1.trans_lt (uEps_neg hepos)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have hUp : |p.1| ≤ 1 := by rw [abs_of_neg hpu]; linarith only [hpR.1,hu1]
  let u := |p.1|
  let v := |p.2|
  let X := u/v
  let Z := X^(1/2:ℝ)/u
  have hu0 : 0 < u := abs_pos.mpr hpu.ne
  have hv0 : 0 < v := abs_pos.mpr hpv.ne
  have hvu : v ≤ u := by
    dsimp [u,v]
    rw [abs_of_neg hpu,abs_of_neg hpv]
    exact neg_le_neg hpR.2.2.1
  have hx : 0 < X := div_pos hu0 hv0
  have hx1 : 1 ≤ X := (one_le_div hv0).2 hvu
  have hxEq : |p.1/p.2| = X := abs_div _ _
  have hz : 0 ≤ Z := by dsimp [Z]; positivity
  have hZ : u^(-1/2:ℝ)*v^(-1/2:ℝ) = Z := by
    have huWeight : u^(-1/2:ℝ) = u^(1/2:ℝ)*u⁻¹ := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
      congr 1 <;> ring
    dsimp only [Z,X]
    rw [huWeight, show (-1/2:ℝ) = -(1/2:ℝ) by ring, Real.rpow_neg hv0.le,
      Real.div_rpow hu0.le hv0.le]
    simp only [div_eq_mul_inv]
    ring
  have hZv : |p.1*p.2|^(-1/2:ℝ) = Z := by
    rw [abs_mul,Real.mul_rpow hu0.le hv0.le]
    exact hZ
  have hIZ : u^(c^2-1/2+theta)*v^(-c^2-1/2-theta) = X^a*Z := by
    rw [← hZ]
    dsimp only [a,X]
    rw [show c^2-1/2+theta = c^2+theta+(-1/2:ℝ) by ring,
      show -c^2-1/2-theta = -(c^2+theta)+(-1/2:ℝ) by ring,
      Real.rpow_add hu0,Real.rpow_add hv0,Real.div_rpow hu0.le hv0.le,
      Real.rpow_neg hv0.le,div_eq_mul_inv]
    ring
  have hpow : 0 ≤ 2-a*(a+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hma.1.le) (show 0 ≤ a+2 by dsimp [a]; positivity)]
  have hSW : (S.radius p)^2*X^a ≤ W := by
    have hsmallW := HW c eps uIn a hc (le_add_of_nonneg_right ht0.le) hma.1.le
      hepos he16 hu1 p hpR (S.radius p) (Ha p hp).2.2.2.2.1 (Ha p hp).2.2.2.2.2.1
    rw [hxEq] at hsmallW
    exact hsmallW.trans
      (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) (huAbs.trans hU1) hpow))
  let dp := scalarDifference S.phi S.phiEps eps
  have hDv : |partialV D dp p| ≤ I*(eps*Ecap)*((S.radius p)^2*X^a)*Z := by
    have Hdv := (Hi p hp).2.2.1
    change |partialV D dp p| ≤ I*eps*theta⁻¹*(S.radius p)^2*
      (u^(c^2-1/2+theta)*v^(-c^2-1/2-theta)) at Hdv
    exact Hdv.trans_eq (by rw [hIZ]; dsimp [Ecap]; ring)
  have hAv : |partialV D S.phi p| ≤ A*Z := by
    simpa only [hZv] using (Ha p hp).2.1
  have hEv := incomingScalarFirstMajorant (hsE.2.1 p hp)
    (hsB.2.2.2.2.1.differentiableOn (by norm_num) p hp)
    (hsE.2.2.2.2.1.differentiableOn (by norm_num) p hp)
    ⟨hepos.le,heone⟩ hI.le (mul_nonneg hepos.le hEc) (mul_le_of_le_one_left hEc heone)
    (by positivity : 0 ≤ (S.radius p)^2*X^a) hz hSW hDv hAv
  have hDu : |partialU D dp p| ≤ B*eps := by
    calc
      _ ≤ B*eps*u^d := (Hd p hp).2.1
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hu0.le hUp hd0)
  have hXT : 1 ≤ X^theta := Real.one_le_rpow hx1 ht0.le
  have hcap : 0 ≤ I*Ecap*W := by positivity
  have hIWN : I*W ≤ N := by dsimp only [N]; linarith only [hA0,hB,hM,hAbs,hcap]
  have hLN : |L/2| ≤ N := by dsimp only [N]; linarith only [hA0,hB,hM,hIW,hcap]
  have hEN : A+I*Ecap*W ≤ N := by dsimp only [N]; linarith only [hB,hM,hIW,hAbs]
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith only [hA0,hB,hM,hIW,hAbs,hcap]
  have hMdiff := (Hm p hp).2.2.2.2.2.1
  change |S.OmegaEpsSq p-S.OmegaSq p| ≤ M*eps*|p.1/p.2|^(c^2+theta) at hMdiff
  rw [hxEq,Real.rpow_add hx] at hMdiff
  rw [hxEq]
  refine H hsB hsE hp hu0 hUp hv0 hvu hepos.le heone ht0 ht1 hLN
    (hDu.trans (by gcongr)) (hEv.trans ?_) ((Ha p hp).1.trans (by gcongr))
    ?_ (hAv.trans ?_) (X^(c^2)) ?_ ?_
  · calc
      _ ≤ N*Z := by gcongr
      _ = _ := by dsimp [Z]; ring
  · calc
      _ ≤ I*(eps*Ecap)*W*Z := hDv.trans (by gcongr)
      _ = (I*W)*(eps/theta)*Z*1 := by dsimp [Ecap]; ring
      _ ≤ N*(eps/theta)*Z*X^theta := by gcongr
      _ = _ := by dsimp [Z]; ring
  · calc
      _ ≤ N*Z := by gcongr
      _ = _ := by dsimp [Z]; ring
  · calc
      _ ≤ X*1 :=
        mul_le_mul (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hc1.le) (pow_le_one₀ hu0.le hUp)
          (sq_nonneg _) hx.le
      _ ≤ _ := by rw [mul_one,mul_comm]; exact le_mul_of_one_le_right hx.le hN1
  · calc
      _ ≤ M*eps*(X^(c^2)*X^theta) := hMdiff
      _ ≤ N*(eps/theta)*(X^(c^2)*X^theta) := by
        gcongr
        exact (le_div_iff₀ ht0).2 (by nlinarith only [mul_nonneg hepos.le (sub_nonneg.mpr ht1)])
      _ = _ := by ring

end CriticalCollapse.RiEps
