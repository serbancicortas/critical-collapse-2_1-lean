module

public import CriticalCollapse.Proofs.RrChainB.DBContract
public import CriticalCollapse.Proofs.RrChainB.DC2MetricAlgebra
public import CriticalCollapse.Proofs.Prio7.RadiusComparisons

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- RR-63-DC2 §3.1: quantitative epsilon metric coefficients and the
absolute lapse difference on the same developments as the complete C
and DB estimates. The outgoing lapse derivative uses only gamma and radius. -/
theorem rr63Dc2_sourceMetricBounds {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D,
      let X := |p.1/p.2|
      let r := S.radius p
      r/3 ≤ S.radiusEps p ∧ S.radiusEps p ≤ 3*r ∧
      partialV D S.radiusEps p ∈ Icc (1/4) (3/4) ∧
      -partialU D S.radiusEps p ∈ Icc (1/4) (3/4) ∧
      |S.OmegaEpsSq p| ≤ C*X^(c^2) ∧
      |S.OmegaEpsSq p-S.OmegaSq p| ≤ C*eps*X^(c^2+theta) ∧
      |partialV D S.OmegaEpsSq p| ≤ C/|p.2| *X^(c^2)*X^theta ∧
      |partialU D (partialV D S.radiusEps) p| ≤ C*r*X^(c^2) ∧
      |partialV D (partialV D S.radiusEps) p| ≤ C/|p.2| *X^theta ∧
      |partialV D (partialV D S.radiusEps) p| ≤ C*r*X^(c^2+1+theta) ∧
      r ≤ |p.1| := by
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨G,hG,UG,hUG,_,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨A,hA,UA,hUA,_,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := Prio7.rr63Db_sourceGammaSharp hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx : x = 1-1/(2*(n:ℝ)) := by dsimp [x]; field_simp
  have htX : theta ≤ (1-x)/20 := by rw [hx]; exact ht.2.trans_eq (by field_simp; ring)
  have hx1 : x < 1 := by rw [hx]; linarith only [show 0 < 1/(2*(n:ℝ)) by positivity]
  have htop : x+theta < 1 := by linarith only [htX,hx1]
  obtain ⟨_,_,UR,hUR,eR,heR,HR⟩ :=
    rr63Dc2I2_sourceRadiusFromMixed hn hL (B*theta⁻¹) theta (by positivity [ht.1]) ht.1 htop
  let U := min UK (min UB (min UG (min UA (min UF (min UR 1)))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eK (min eB (min eF (min eR (min (1/16:ℝ) eP))))
  let N := G+F+K
  let J := Real.exp K*2*G
  let T := (A+B*theta⁻¹)*W
  let C := J+(N+N^2*W)+J*(G+B+4*T)+3*|L| *J+T+(A+B*theta⁻¹)+1
  have ht0 := ht.1
  have hG0 := zero_le_one.trans hG
  have hA0 := zero_le_one.trans hA
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨C,by dsimp [C]; positivity,U,
    lt_min hUK (lt_min hUB (lt_min hUG (lt_min hUA (lt_min hUF (lt_min hUR one_pos))))),
    e,lt_min heK (lt_min heB (lt_min heF (lt_min heR (lt_min (by norm_num)
      (by dsimp [eP]; positivity))))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D p hp X r
  have hUc : U ≤ UK ∧ U ≤ UB ∧ U ≤ UG ∧ U ≤ UA ∧ U ≤ UF ∧ U ≤ UR ∧ U ≤ 1 := by
    simp [U,min_le_iff]
  obtain ⟨hUK',hUB',hUG',hUA',hUF',hUR',hU1⟩ := hUc
  have hec : e ≤ eK ∧ e ≤ eB ∧ e ≤ eF ∧ e ≤ eR ∧ e ≤ 1/16 ∧ e ≤ eP := by
    simp [e,min_le_iff]
  obtain ⟨heK',heB',heF',heR',he16',heP'⟩ := hec
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hepos := he.1
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have heone : eps ≤ 1 := he16.trans (by norm_num)
  have hei : eps ∈ Icc (0:ℝ) 1 := ⟨hepos.le,heone⟩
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
  have Hc := HK c hc uIn (liftU hUK') eps (liftE heK') S hdomB hdomE hdB hdE
  have Hd := HB c hc uIn (liftU hUB') eps (liftE heB') S hdomB hdomE hdB hdE
  have Ha := HA U e hUA' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB
  have Hf := HF c hc uIn (liftU hUF') eps (liftE heF') S hdomB hdomE hdB hdE
  have Hrad := HR c uIn eps hc (liftU hUR') (liftE heR') S hdomB hdomE hdB hdE
    (fun q hq => by simpa only [mul_assoc,mul_left_comm,mul_comm] using (Hd q hq).2.2.2.1)
  obtain ⟨hgReg,hgPos,hgBound⟩ := HG c uIn hc hu.2 (huAbs.trans hUG') S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at hgReg hgPos hgBound
  have hreg (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
  have hpR := hreg p hp
  have hpu := hpR.2.1.trans_lt (uEps_neg hepos)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have hV := abs_pos.mpr hpv.ne
  have hXeq : X*|p.2| = |p.1| := by dsimp [X]; rw [abs_div,div_mul_cancel₀ _ hV.ne']
  have hX : 1 ≤ X := by
    dsimp [X]
    rw [abs_div,le_div_iff₀ hV,one_mul,abs_of_neg hpu,abs_of_neg hpv]
    exact neg_le_neg hpR.2.2.1
  have hθ : theta ≤ (1-c^2)/20 := by rw [hc]; exact htX
  have hpow : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
    nlinarith only [hθ,hc1,sq_nonneg (1-c^2)]
  have hpU : |p.1| ≤ 1 := by rw [abs_of_neg hpu]; linarith only [hpR.1,hu1]
  let g := fun q => S.OmegaSq q/partialV D S.radius q
  let gB := fun q => S.OmegaSq q/partialV S.domain S.radius q
  let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
  have hgEq : EqOn g gB D := by
    intro q hq
    dsimp [g,gB]
    rw [Model2.partialV_subset hsub hsE.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))]
  have hg := hgBound p (hsub hp)
  have hδl : |logarithmicGammaDifference gB ge eps p| ≤ K*eps :=
    (Hc p hp).2.1.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (abs_nonneg _) hpU hpow))
  obtain ⟨hr,hComp,hGap,hVL,hVU,hUL,hUU,_⟩ := Hrad p hp
  have hRv : 0 < partialV D S.radiusEps p := by linarith only [hVL]
  have hRv1 : |partialV D S.radiusEps p| ≤ 1 := by rw [abs_of_pos hRv]; exact hVU.trans (by norm_num)
  have hgePos : 0 < ge p := div_pos (hsE.2.2.2.2.2.1 p hp) hRv
  have hEq : S.OmegaEpsSq p = ge p*partialV D S.radiusEps p :=
    (div_mul_cancel₀ _ hRv.ne').symm
  have hOe : |S.OmegaEpsSq p| ≤ J*X^(c^2) := by
    rw [abs_of_pos (hsE.2.2.2.2.2.1 p hp)]
    have H := rr63Db_weightedWaveLapse (R := 1) (W := X^(c^2)) (hgPos p (hsub hp)) hgePos hX (sq_nonneg c)
      hG (Real.rpow_nonneg (abs_nonneg _) _) hK.le hei
      ((le_abs_self _).trans hg.1) hδl hEq (hVU.trans (by norm_num)) (by simp)
    simpa only [one_pow,one_mul,J] using H
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have reUpper := (Prio7.r63b5_radiusFromOutgoing hsE.2.1
    (hsE.2.2.2.1.of_le (by norm_num)) hpR.2.2.1 hseg
    ((hdE.1 _ (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl)
    (fun t ht' => ⟨(Hrad _ (hseg t ht')).2.2.2.1,(Hrad _ (hseg t ht')).2.2.2.2.1⟩)).2
  have hRe : S.radiusEps p ≤ 3*r := by
    change S.radiusEps p ≤ 3*S.radius p
    linarith only [reUpper,hGap]
  have hsmall := HW c eps uIn hc hepos he16 hu1 p hpR |p.1| (abs_nonneg _) le_rfl
  have hsW : |p.1|^2*X^(c^2) ≤ W := hsmall.trans
    (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) (huAbs.trans hU1)
      (by linarith only [hpow,ht0])))
  obtain ⟨_,_,_,_,_,hrU,hRvB,_,_,_,_,hRvvB,_⟩ := Ha p hp
  have hrW : r*|p.1| *X^(c^2) ≤ W := by
    apply le_trans _ hsW
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
    exact (mul_le_mul_of_nonneg_right hrU (abs_nonneg _)).trans_eq (by ring)
  have hrW2 : r^2*X^(c^2) ≤ W := by
    apply le_trans _ hsW
    gcongr
  have hOdiff : |S.OmegaEpsSq p-S.OmegaSq p| ≤ (N+N^2*W)*eps*X^(c^2+theta) := by
    apply Prio7.rr63Dc2_lapseDifferenceGammaBound hsB hsE hp
      (by linarith only [hRvB]) hRv.ne' hN hepos.le (by positivity) (by positivity) hW.le hrW2 hRv1
    · change |g p| ≤ _
      rw [hgEq hp]
      exact hg.1.trans (by gcongr; dsimp [N]; linarith only [hF,hK])
    · change |ge p-g p| ≤ _
      rw [hgEq hp]
      exact (Hf p hp).1.trans (by gcongr; dsimp [N]; linarith only [hG0,hK])
    · exact (Hc p hp).2.2.1.trans (by gcongr; dsimp [N]; linarith only [hG0,hF])
  let dr := radiusDifference S.radius S.radiusEps
  have hvEq : EqOn (partialV D dr) (fun q => partialV D S.radiusEps q-partialV D S.radius q) D :=
    fun q hq => partialV_sub (hsE.2.1 q hq)
      (hsE.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hsB.2.2.2.1.differentiableOn (by norm_num) q hq)
  have hvvEq : partialV D (partialV D S.radiusEps) p =
      partialV D (partialV D S.radius) p+partialV D (partialV D dr) p := by
    have hrE3 : ContDiffOn ℝ 3 S.radiusEps D := hsE.2.2.2.1.of_le (by norm_num)
    have hrB3 : ContDiffOn ℝ 3 S.radius D := hsB.2.2.2.1.of_le (by norm_num)
    rw [partialV_congr hvEq hp,partialV_sub (hsE.2.1 _ hp)
      ((contDiffOn_partialV (n := 2) hrE3 hsE.2.1).differentiableOn (by norm_num) p hp)
      ((contDiffOn_partialV (n := 2) hrB3 hsB.2.1).differentiableOn (by norm_num) p hp)]
    ring
  have hRvv : |partialV D (partialV D S.radiusEps) p| ≤ T/|p.2| *X^theta :=
    rr63Dc2_epsilonRadiusSecondBound hX hV hA0 hB.le hW.le ht0 hei hr hXeq hrW
      hRvvB (Hd p hp).2.2.2.2.1 hvvEq
  have hgLog : ContDiffOn ℝ 1 (fun q => Real.log (gB q)) S.domain :=
    (hgReg.of_le (by norm_num)).log (fun q hq => (hgPos q hq).ne')
  have hgeReg : ContDiffOn ℝ 1 ge D := (hsE.2.2.1.of_le (by norm_num)).div
    (contDiffOn_partialV (n := 1) (hsE.2.2.2.1.of_le (by norm_num)) hsE.2.1)
    (fun q hq => ne_of_gt (by linarith only [(Hrad q hq).2.2.2.1]))
  have hgeLog : ContDiffOn ℝ 1 (fun q => Real.log (ge q)) D :=
    hgeReg.log (fun q hq => (div_pos (hsE.2.2.2.2.2.1 q hq)
      (by linarith only [(Hrad q hq).2.2.2.1])).ne')
  have hgDiff := hgLog.differentiableOn one_ne_zero p (hsub hp)
  have hgBoundD : |partialV D (fun q => Real.log (gB q)) p| ≤ G/|p.2| := by
    rw [Model2.partialV_subset hsub hsE.2.1 hp hgDiff]
    exact hg.2.2
  have hδlEq : EqOn (logarithmicGammaDifference g ge eps) (logarithmicGammaDifference gB ge eps) D :=
    fun q hq => by dsimp [logarithmicGammaDifference]; rw [hgEq hq]
  have hdlog : |partialV D (logarithmicGammaDifference gB ge eps) p| ≤ B*eps/|p.2| := by
    rw [← partialV_congr hδlEq hp]
    exact (Hd p hp).2.2.2.2.2.1
  have hgeV := rr63Dc2_epsilonLogGammaBound hp hsE.2.1 (hgDiff.mono hsub)
    (hgeLog.differentiableOn one_ne_zero p hp) hei hB.le hgBoundD hdlog
  have hDE := Prio7.rrF1D_sourceContract hn hL hc hU1 he16' heP'
    uIn hu eps he S hdomB hdomE hdB hdE
  have hOV := rr63Dc2_outgoingLapseDerivativeBound (hsE.2.1 p hp) (hsE.2.2.2.2.2.1 p hp)
    (hsE.2.2.1.differentiableOn (by norm_num) p hp) hJ (add_nonneg hG0 hB.le) hT
    (by positivity) (Real.one_le_rpow hX ht0.le) hOe hVL hRvv hgeV
    ((hDE.1 p hp).2.2.2.1)
  have hRVU : |partialU D (partialV D S.radiusEps) p| ≤ (3*|L| *J)*r*X^(c^2) := by
    have H : partialU D (partialV D S.radiusEps) p = (L/2)*S.OmegaEpsSq p*S.radiusEps p := by
      linarith only [(hsE.2.2.2.2.2.2 p hp).2.1]
    have hrE := (hdE.1 p hp).1
    rw [H,abs_mul,abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hrE]
    calc
      _ ≤ (|L| /2)*(J*X^(c^2))*(3*r) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ |L| *J*r*X^(c^2) := by positivity
        nlinarith only [this]
  have hRvvStrong : |partialV D (partialV D S.radiusEps) p| ≤
      (A+B*theta⁻¹)*r*X^(c^2+1+theta) := by
    have H := (Hd p hp).2.2.2.2.1
    have Hp : X^(c^2+1) ≤ X^(c^2+1+theta) :=
      Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right ht0.le)
    have H1 : |partialV D (partialV D S.radius) p| ≤ A*r*X^(c^2+1+theta) :=
      hRvvB.trans (mul_le_mul_of_nonneg_left Hp (mul_nonneg hA0 hr))
    have H2 : |partialV D (partialV D dr) p| ≤ B*theta⁻¹*r*X^(c^2+1+theta) := by
      apply H.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB.le heone)
          (by positivity : 0 ≤ theta⁻¹)) hr) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [hvvEq]
    exact (abs_add_le _ _).trans ((add_le_add H1 H2).trans_eq (by ring))
  have hStrong0 : 0 ≤ A+B*theta⁻¹ := by positivity
  have hN0 : 0 ≤ N+N^2*W := by positivity
  have hJ0 : 0 ≤ J*(G+B+4*T) := by positivity
  have hL0 : 0 ≤ 3*|L| *J := by positivity
  have hco1 : J ≤ C := by dsimp only [C]; linarith
  have hco2 : N+N^2*W ≤ C := by dsimp only [C]; linarith
  have hco3 : J*(G+B+4*T) ≤ C := by dsimp only [C]; linarith
  have hco4 : 3*|L| *J ≤ C := by dsimp only [C]; linarith
  have hco5 : T ≤ C := by dsimp only [C]; linarith
  have hco6 : A+B*theta⁻¹ ≤ C := by dsimp only [C]; linarith
  exact ⟨hComp,hRe,⟨hVL,hVU⟩,⟨hUL,hUU⟩,
    hOe.trans (by gcongr),hOdiff.trans (by gcongr),hOV.trans (by gcongr),
    hRVU.trans (by gcongr),hRvv.trans (by gcongr),hRvvStrong.trans (by gcongr),hrU⟩

end CriticalCollapse.RrChainB
