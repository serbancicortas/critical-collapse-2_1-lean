module

public import CriticalCollapse.Proofs.RiEps.BondiExactSource
public import CriticalCollapse.Proofs.RrChainB.DBSourceLogJet

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the first radial scalar weight
on the entire prescribed Region I image. The first outgoing scalar jet
comes from the improved scalar difference estimate and the background
jet. The inverse and the lower radius bound come from the source data. -/
theorem rieBC3_firstRadialScalar_onSource {n : ℕ} {Lambda theta : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) :
    ∃ C > 0, ∃ U > 0, ∃ e ∈ Ioc (0 : ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData
        (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      S.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps))
        S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radiusEps
      let BE := chart '' D
      let phiB := fun q => S.phiEps (Function.invFunOn chart D q)
      ∀ p ∈ D, |partialV BE phiB (chart p)| ≤ C*|p.1*p.2|^(-1/2 : ℝ) := by
  obtain ⟨UI,hUI,eI,heI,A,hA,C2,hC2,HI⟩ :=
    RrChainB.rr63Dc2I2_uniformSourceContract hn hLambda ht
  obtain ⟨B,hB,UB,hUB,hUB1,HB⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hLambda
  obtain ⟨W,hW,HW⟩ := RrChainB.rr63Dc2I2_shiftedSmallWeight hn hLambda
  obtain ⟨UC,hUC,HC⟩ := rieBC3_exactConversions_onSource hn hLambda
  let Q : ℝ := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hQden : Q*(2*(n : ℝ)) = 2*(n : ℝ)-1 := by dsimp [Q]; field_simp
  have hQ0 : 0 < Q := div_pos (by linarith only [hnR]) (by positivity)
  have hQt : Q+theta < 1 := by
    have hh := (le_div_iff₀ (show 0 < 40*(n : ℝ) by positivity)).mp ht.2
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n : ℝ) by positivity)).mp
    nlinarith only [hQden,hh]
  have hQexp : 0 < 2-Q*(Q+1) := by
    nlinarith only [mul_pos (show 0 < 1-Q by linarith only [ht.1,hQt])
      (show 0 < Q+2 by positivity)]
  obtain ⟨UT,hUT,HT⟩ := LocRi191.improveA3_small_rpow C2 (2-Q*(Q+1)) hC2.le hQexp
  let U := min UI (min UB (min UC UT))
  let eP := 1/(16*(1+|Real.log (|Lambda|)/Real.log 4|))
  let e := min eI (min (1/16) eP)
  let C := 2*(B+A*theta⁻¹*W)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have ht0 : 0 < theta := ht.1
  have he16 : e ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  have heP : e ≤ eP := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C,by dsimp only [C]; positivity,U,lt_min hUI (lt_min hUB (lt_min hUC.1 hUT)),
    e,⟨lt_min heI (lt_min (by norm_num) (by dsimp [eP]; positivity)),he16⟩,?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D chart BE phiB p hp
  have hUB' : U ≤ UB := (min_le_right _ _).trans (min_le_left _ _)
  have hUC' : U ≤ UC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUT' : U ≤ UT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hU1 := hUB'.trans hUB1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have he0 := he.1
  have hE16 := (he.2.trans_le (min_le_left _ _)).le.trans he16
  have he1 : eps ≤ 1 := hE16.trans (by norm_num)
  have heu : eps < eps1 uIn := he.2.trans_le (min_le_right _ _)
  have liftU {V : ℝ} (hV : U ≤ V) : uIn ∈ Ico (-V) 0 :=
    ⟨by linarith only [hu.1,hV],hu.2⟩
  have heI' : eps ∈ Ioo 0 (min eI (eps1 uIn)) :=
    ⟨he0,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) heu⟩
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) := by
    have H := HT |uIn| ⟨abs_nonneg _,hcut.trans hUT'⟩
    rw [hc]
    change |uIn|^(2-Q*(Q+1)) ≤ _
    apply (le_div_iff₀ (show 0 < 2*C2 by positivity)).2
    nlinarith only [H]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he0.le hE16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hLambda hc0 hc1 he0 hE16 hu1
      ((he.2.trans_le (min_le_left _ _)).le.trans heP)
  have hpR : p ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hp
  have hpu := hpR.2.1.trans_lt (uEps_neg he0)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c Lambda eps p.1 hLambda hce hpu)
  have hpU := abs_pos.mpr hpu.ne
  have hpV := abs_pos.mpr hpv.ne
  have hbase := HB U e hUB' he16 heP c hc uIn hu eps he S hdomB hdomE hdB p hp
  let s := c^2+theta
  let P := |p.1/p.2|^s
  let w := |p.1*p.2|^(-1/2 : ℝ)
  let Z := |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)
  have hZ : Z = P*w := by
    dsimp only [Z,P,w]
    rw [abs_div,abs_mul,Real.div_rpow hpU.le hpV.le,Real.mul_rpow hpU.le hpV.le,
      div_eq_mul_inv (|p.1|^s) (|p.2|^s),← Real.rpow_neg hpV.le,
      show c^2-1/2+theta = s+(-1/2) by dsimp [s]; ring,
      show -c^2-1/2-theta = -s+(-1/2) by dsimp [s]; ring,
      Real.rpow_add hpU,Real.rpow_add hpV]
    ring
  have hw : 0 ≤ w := Real.rpow_nonneg (abs_nonneg _) _
  have hCs : c^2 ≤ s := le_add_of_nonneg_right ht.1.le
  have hs1 : s ≤ 1 := by dsimp [s]; rw [hc]; exact hQt.le
  have hr0 := hbase.2.2.2.2.1
  have hrU := hbase.2.2.2.2.2.1
  have hgeom := HW c eps uIn s hc hCs hs1 he0 hE16 hu1 p hpR (S.radius p) hr0 hrU
  have hpow : 0 ≤ 2-s*(s+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1)
      (show 0 ≤ s+2 by linarith only [hCs,sq_nonneg c])]
  have hW' : (S.radius p)^2*P ≤ W := hgeom.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (abs_nonneg uIn) (hcut.trans hU1) hpow) hW.le)
  have ha := (HI c hc uIn (liftU (min_le_left _ _)) hsmall eps heI'
    S hdomB hdomE hdB hdE p hp).2.2.1
  have ha' : |partialV D (scalarDifference S.phi S.phiEps eps) p| ≤ (A*theta⁻¹*W)*w := by
    change _ ≤ A*eps*theta⁻¹*(S.radius p)^2*Z at ha
    rw [hZ] at ha
    calc
      _ ≤ A*eps*theta⁻¹*(S.radius p)^2*(P*w) := ha
      _ = (A*eps*theta⁻¹)*((S.radius p)^2*P)*w := by ring
      _ ≤ (A*1*theta⁻¹)*W*w := by gcongr
      _ = _ := by ring
  let b := fun q => (1-eps)*S.phi q
  have hbReg : ContDiffOn ℝ 3 b D := contDiffOn_const.mul (S.solution.2.2.2.2.1.mono hsub)
  have hvb : |partialV D b p| ≤ B*w := by
    rw [show partialV D b p = (1-eps)*partialV D S.phi p from
      GT03.partialV_const_mul _ (S.solutionEps.2.1 p hp)
        ((S.solution.2.2.2.2.1.mono hsub).differentiableOn (by norm_num) p hp),
      abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    exact (mul_le_mul (by linarith only [he0]) hbase.2.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsum : partialV D S.phiEps p = partialV D b p +
      partialV D (scalarDifference S.phi S.phiEps eps) p := by
    rw [show scalarDifference S.phi S.phiEps eps = fun q => S.phiEps q-b q from rfl,
      partialV_sub (S.solutionEps.2.1 p hp)
        (S.solutionEps.2.2.2.2.1.differentiableOn (by norm_num) p hp)
        (hbReg.differentiableOn (by norm_num) p hp)]
    ring
  have hjet : |partialV D S.phiEps p| ≤ (B+A*theta⁻¹*W)*w := by
    rw [hsum]
    calc
      _ ≤ |partialV D b p|+|partialV D (scalarDifference S.phi S.phiEps eps) p| := abs_add_le _ _
      _ ≤ B*w+(A*theta⁻¹*W)*w := add_le_add hvb ha'
      _ = _ := by ring
  have hconv := HC c hc uIn (liftU hUC') eps ⟨he0,lt_min
    (he.2.trans_le ((min_le_left _ _).trans he16)) heu⟩ S hdomB hdomE hdB hdE
  have hscalar := hconv.2.2.1 S.phiEps (by simp)
  have hP := (epsilon_radiusLower_from_sourceData hLambda.le
    (div_pos (RrChainA.rrP_curveCoefficient_pos hLambda) (by norm_num))
    hce (uEps_neg he0) S hdomB hdomE rfl hdB hdE p hp).1
  change |partialV BE phiB (chart p)| ≤ C*w
  have hP0 : 0 ≤ partialV D S.radiusEps p := by linarith only [hP]
  rw [(hscalar.2 p hp).2.1,abs_div,abs_of_nonneg hP0]
  calc
    _ ≤ ((B+A*theta⁻¹*W)*w)/(1/2) :=
      div_le_div₀ ((abs_nonneg _).trans hjet) hjet (by norm_num) hP
    _ = _ := by dsimp only [C]; ring

end CriticalCollapse.RiEps
