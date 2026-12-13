module

public import CriticalCollapse.Proofs.RiEps.BondiSecondScalarOnSource
public import CriticalCollapse.Proofs.RiEps.BackgroundScalarMixedRegistered
public import CriticalCollapse.Proofs.RiEps.BackgroundIncomingRestriction
public import CriticalCollapse.Proofs.RiEps.DifferenceLapseSource
public import CriticalCollapse.Proofs.Prio7.SourceC2Cutoff

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull NCData GammaCe Ri211 Elem Rrx294 RrChainB

/-- RIE-BC3 (RIEPS-CLOSE §5.3): the background mixed scalar bound
has one cutoff and coefficient for both signs of the source exponent. -/
private theorem backgroundMixedUniform {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ B > 0, ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ O r f : ℝ × ℝ → ℝ,
      let D := regionK (c^2) (curveCoeffEps c L 0/4) uIn
      IsDoubleNullSolution 3 L D O r f →
      HasCenterData D (phiCenterLog c) O r f →
      ∀ p ∈ D, |partialU D (partialV D f) p| ≤ B/|p.1|^2*|p.1/p.2|^(1/2:ℝ) := by
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ d := div_nonneg (by linarith only [hnR]) (by positivity)
  let a := Real.sqrt d
  have ha : a^2 = d := Real.sq_sqrt hd
  have hb : (-a)^2 = d := by rw [neg_sq,ha]
  obtain ⟨UP,hUP,P,hP,HP⟩ :=
    background_scalar_mixed_registered hn hL (rr63Dc2I2_backgroundParameter (Λ := L) hn ha)
  obtain ⟨UM,hUM,M,hM,HM⟩ :=
    background_scalar_mixed_registered hn hL (rr63Dc2I2_backgroundParameter (Λ := L) hn hb)
  refine ⟨max P M,hP.trans_le (le_max_left _ _),min UP UM,lt_min hUP.1 hUM.1,?_⟩
  intro c hc uIn hu O r f D hs hdata p hp
  have hprod : (c-a)*(c+a) = 0 := by nlinarith only [show c^2 = d from hc,ha]
  have hcut : |uIn| ≤ min UP UM := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hsign : c = a ∨ c = -a := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  rcases hsign with rfl | rfl
  · exact (HP uIn hu.2 (hcut.trans (min_le_left _ _)) O r f hs hdata p hp).trans (by
      gcongr
      exact le_max_left _ _)
  · exact (HM uIn hu.2 (hcut.trans (min_le_right _ _)) O r f hs hdata p hp).trans (by
      gcongr
      exact le_max_right _ _)

/-- RIE-BC3 (RIEPS-CLOSE §5.3): the outgoing second jet of the
incoming scalar difference is computed in the prescribed domain. -/
private theorem scalarDifference_mixedThird {D : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} {f fe : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) (he : ContDiffOn ℝ 3 fe D)
    (hp : p ∈ D) :
    partialU D (partialV D (partialV D (scalarDifference f fe eps))) p =
      partialU D (partialV D (partialV D fe)) p -
        (1-eps)*partialU D (partialV D (partialV D f)) p := by
  have hV (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 3 g D) :
      ContDiffOn ℝ 1 (partialV D (partialV D g)) D :=
    contDiffOn_partialV (contDiffOn_partialV hg hD) hD
  have hEq : EqOn (partialV D (partialV D (scalarDifference f fe eps)))
      (fun q => partialV D (partialV D fe) q-(1-eps)*partialV D (partialV D f) q) D := by
    intro q hq
    have h := epsilonScalar_secondV_from_difference hD
      (hf.of_le (by norm_num)) (he.of_le (by norm_num)) (eps := eps) hq
    linarith only [h]
  have dF := (hV f hf).differentiableOn (by norm_num) p hp
  have dE := (hV fe he).differentiableOn (by norm_num) p hp
  rw [partialU_congr hEq hp,partialU_sub (hD p hp) dE (dF.const_mul _),
    GT03.partialU_const_mul _ (hD p hp) dF]

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the three scalar one-null
Bondi estimates on the actual Region I radial image within the common
difference range. A single coefficient works throughout that range. -/
theorem rieBC3_oneNullScalar_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radiusEps
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => S.phiEps (inv q)
      let nf := fun q => BondiConv2.bondiN BE (-2*partialU D S.radiusEps (inv q)) phiB q
      ∀ p ∈ D,
        |nf (chart p)| ≤ C/|p.1| ∧
        |partialV BE nf (chart p)| ≤ C/|p.1|^2*|p.1/p.2|^(1/2:ℝ) ∧
        |partialV BE (partialV BE nf) (chart p)| ≤ C/|p.1|^3*|p.1/p.2|^(3/2:ℝ) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  have ht0 : 0 < theta := ht.1
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨B,hB,UB,hUB,HB⟩ := backgroundMixedUniform hn hL
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨T,hT,UT,hUT,eT,heT,HT⟩ := Prio7.rr63Dc2_sourceContractOnCutoff hn hL heta
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  let U := min UA (min UB (min UM (min UT (min UF (min UJ UO)))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min (1/16) (min eP (min eM (min eT eF)))
  let C0 := A+F
  let C1 := B+T*theta⁻¹*W
  let C2 := A*(1+W)+T*theta⁻¹^2*W
  let C := C0+4*C1+16*C2+64*M*W*C1
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have he16' : e ≤ 1/16 := min_le_left _ _
  have heP' : e ≤ eP := by simp [e,min_le_iff]
  refine ⟨C,by dsimp [C,C0,C1,C2]; positivity,U,
    lt_min hUA (lt_min hUB (lt_min hUM (lt_min hUT (lt_min hUF (lt_min hUJ.1 hUO.1))))),
    e,⟨lt_min (by norm_num) (lt_min (by dsimp [eP]; positivity)
      (lt_min heM (lt_min heT heF))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D chart BE inv phiB nf p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,(min_le_left _ _ : U ≤ UA).trans hUA1]
  have hcut : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu1]
  have he16 := (liftE he16').2.le.trans (min_le_left _ _)
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hDE,hDB]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1
      ((liftE heP').2.le.trans (min_le_left _ _))
  have hsE := S.solutionEps
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have Ha := HA U e (min_le_left _ _) he16' heP' c hc uIn hu eps he S hDB hDE hdB p hp
  have Hm := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE p hp
  have Ht := HT c hc uIn (liftU (by simp [U,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE p hp
  have Hf := HF c hc uIn (liftU (by simp [U,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE p hp
  have Hj := (HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps
    (liftE he16') S hDB hDE hdB hdE).2.2.2 p hp
  have ho := (HO c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE he16')).2.2
  have hCl : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact ho
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  let u := |p.1|
  let v := |p.2|
  let X := |p.1/p.2|
  let a := c^2+theta
  let w1 := X^(1/2:ℝ)/u^2
  let w2 := X^(3/2:ℝ)/u^3
  have hu0 : 0 < u := abs_pos.mpr huP.ne
  have hv0 : 0 < v := abs_pos.mpr hvP.ne
  have hvu : v ≤ u := by dsimp [u,v]; rw [abs_of_neg huP,abs_of_neg hvP]; exact neg_le_neg hpR.2.2.1
  have hXV : X = u/v := abs_div _ _
  have hXU : X*v = u := by rw [hXV]; exact div_mul_cancel₀ _ hv0.ne'
  have hX1 : 1 ≤ X := hXV ▸ (one_le_div hv0).2 hvu
  have hx : 0 < X := zero_lt_one.trans_le hX1
  have huL : u ≤ 1 := by dsimp [u]; rw [abs_of_neg huP]; linarith only [hpR.1,hu1]
  have htheta' : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  have ha := (Prio7.rr63Dc2_subcriticalSourceMargin hn hc htheta').1
  have hpow : 0 ≤ 2-a*(a+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ a+2 by dsimp [a]; positivity)]
  have Hsmall := HW c eps uIn a hc (le_add_of_nonneg_right ht.1.le) ha.le
    he.1 he16 hu1 p hpR u hu0.le le_rfl
  have hgain : u^2*X^a ≤ W := Hsmall.trans
    (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hpow))
  obtain ⟨hbu,_,_,hBuvv,hr0,hrU,_,_,_,_,_,_,_⟩ := Ha
  have hrGain : S.radius p*u*X^a ≤ W := by
    refine le_trans ?_ hgain
    rw [pow_two]
    gcongr
  have hUB' : U ≤ UB := by simp [U,min_le_iff]
  have hbRaw := HB c hc uIn (liftU hUB') S.OmegaSq S.radius S.phi
    (hDB ▸ S.solution) (hDB ▸ hdB) p (hDB ▸ hsub hp)
  rw [← hDB] at hbRaw
  have hb : |partialU D (partialV D S.phi) p| ≤ B*w1 := by
    have eq := (background_scaledIncomingJets_restrict hsub S.solution.2.1 hsE.2.1
      S.solution.2.2.2.2.1 1).2.2.1 hp
    simp only [one_mul] at eq
    rw [eq]
    exact hbRaw.trans_eq (by dsimp [w1,u,X]; ring)
  have hbaseUVV : |p.1*p.2|^(-(3:ℝ)/2) = w2 := by
    rw [(Prio7.rr63Dc2_similarityWeightIdentities (s := a) huP.ne hvP.ne).2.2.1]
    change v⁻¹^3*X^(-(3:ℝ)/2) = w2
    rw [show (-(3:ℝ)/2) = -(3/2) by ring,Real.rpow_neg hx.le]
    have hvu' : u = X*v := hXU.symm
    dsimp only [w2]
    rw [hvu',mul_pow,← Real.rpow_natCast X 3]
    rw [show (↑(3:ℕ):ℝ) = (3/2:ℝ)+(3/2:ℝ) by norm_num,Real.rpow_add hx]
    field_simp
  have hpower (s : ℝ) : u^s*v^(-s-1) = X^s/v := by
    exact ((Prio7.rr63Dc2_similarityWeightIdentities (s := s) huP.ne hvP.ne).2.2.2).trans (by
      change v⁻¹*X^s = X^s/v
      ring)
  have hw1 : w1/v = w2 := by
    dsimp only [w1,w2]
    rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add hx,Real.rpow_one,hXV]
    field_simp
  have hVweight : X^a/v ≤ W*w2 := by
    have hh : X ≤ X^(3/2:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1:ℝ) ≤ 3/2)
    calc
      _ = (u^2*X^a)*X/u^3 := by rw [hXV]; field_simp
      _ ≤ W*X^(3/2:ℝ)/u^3 := by gcongr
      _ = _ := by dsimp [w2]; ring
  have hUVweight : S.radius p*(u^(c^2-1/2+theta)*v^(-c^2-1/2-theta)) ≤ W*w1 := by
    have hEq : u^(c^2-1/2+theta)*v^(-c^2-1/2-theta) = X^a*X^(1/2:ℝ)/u := by
      rw [show c^2-1/2+theta = a+1/2-1 by dsimp [a]; ring,
        show -c^2-1/2-theta = -(a+1/2) by dsimp [a]; ring,
        Real.rpow_sub_one hu0.ne', Real.rpow_neg hv0.le, hXV,
        ← Real.rpow_add (div_pos hu0 hv0),Real.div_rpow hu0.le hv0.le]
      ring
    rw [hEq]
    calc
      _ = (S.radius p*u*X^a)*w1 := by dsimp [w1]; field_simp
      _ ≤ _ := by gcongr
  have hBuvv' : |partialU D (partialV D (partialV D S.phi)) p| ≤ A*(1+W)*w2 := by
    change _ ≤ A*(|p.1*p.2|^(-(3:ℝ)/2)+u^(c^2)*v^(-c^2-1)) at hBuvv
    rw [hbaseUVV,hpower] at hBuvv
    have hle : X^(c^2)/v ≤ W*w2 :=
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1 (le_add_of_nonneg_right ht.1.le)) hv0.le).trans hVweight
    exact hBuvv.trans ((by gcongr : A*(w2+X^(c^2)/v) ≤ A*(w2+W*w2)).trans_eq (by ring))
  let f := scalarDifference S.phi S.phiEps eps
  have hDuv : |partialU D (partialV D f) p| ≤ T*theta⁻¹*W*w1 := by
    calc
      _ ≤ (T*eps*theta⁻¹)*(S.radius p*(u^(c^2-1/2+theta)*v^(-c^2-1/2-theta))) :=
        Ht.2.2.2.1.trans_eq (by ring)
      _ ≤ (T*1*theta⁻¹)*(W*w1) := by gcongr
      _ = _ := by ring
  have hDuvv : |partialU D (partialV D (partialV D f)) p| ≤ T*theta⁻¹^2*W*w2 := by
    have h := Ht.2.2.1
    change _ ≤ T*eps*theta⁻¹^2*u^a*v^(-c^2-1-theta) at h
    rw [show -c^2-1-theta = -a-1 by dsimp [a]; ring] at h
    calc
      _ ≤ (T*eps*theta⁻¹^2)*(X^a/v) := h.trans_eq (by rw [← hpower]; ring)
      _ ≤ (T*1*theta⁻¹^2)*(W*w2) := by gcongr
      _ = _ := by ring
  have hDu : |partialU D f p| ≤ F/u := by
    have h := Hf.2.1
    have hdelta : 0 ≤ 1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta := by
      have hcne : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
      have ht' : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
      rw [show 1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta =
        (1-c^2)*(3+2*c^2)/2-4*theta by field_simp [hcne]; ring]
      nlinarith only [ht',hc1,mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg c)]
    calc
      _ ≤ F*eps*u^(1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta) := h
      _ ≤ F*1*1 := by gcongr; exact Real.rpow_le_one hu0.le huL hdelta
      _ ≤ F/u := by
        rw [mul_one,mul_one]
        exact (le_div_iff₀ hu0).2 (mul_le_of_le_one_right hF.le huL)
  have split {x b y K J w : ℝ} (heq : x = y-(1-eps)*b) (hb' : |b| ≤ K*w)
      (hx' : |x| ≤ J*w) : |y| ≤ (K+J)*w := by
    have heq' : y = x+(1-eps)*b := by linarith only [heq]
    rw [heq']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    have hscale : (1-eps)*|b| ≤ |b| :=
      mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he.1])
    exact (add_le_add hx' (hscale.trans hb')).trans_eq (by ring)
  have jets := scalarDifference_lapse_jets hsE.2.1 hs.2.2.2.2.1 hsE.2.2.2.2.1 (eps := eps) hp
  have huE : |partialU D S.phiEps p| ≤ C0/u := by
    have b0 : |partialU D S.phi p| ≤ A*(1/u) := hbu.trans_eq (by dsimp [u]; ring)
    have d0 : |partialU D f p| ≤ F*(1/u) := hDu.trans_eq (by ring)
    exact (split jets.1 b0 d0).trans_eq (by dsimp [C0]; ring)
  have huvE := split jets.2.2.2 hb hDuv
  have huvvE := split (scalarDifference_mixedThird hsE.2.1 hs.2.2.2.2.1 hsE.2.2.2.2.1 hp) hBuvv' hDuvv
  have ec1 := Calc.partialV_partialU_comm hsE.2.1 hCl (hsE.2.2.2.2.1.of_le (by norm_num)) hp
  have ec2 := Calc.iterate_partialV_partialU_comm hsE.2.1 hCl 2 hsE.2.2.2.2.1 hp
  change partialV D (partialV D (partialU D S.phiEps)) p =
    partialU D (partialV D (partialV D S.phiEps)) p at ec2
  let P := partialV D S.radiusEps p
  let R := partialV D (partialV D S.radiusEps) p
  obtain ⟨_,_,hP,_,_,_,_,_,_,hR,_⟩ := Hm
  have hR' : |R| ≤ M*W/v := by
    change _ ≤ M*S.radius p*X^(c^2+1+theta) at hR
    rw [show c^2+1+theta = a+1 by dsimp [a]; ring,Real.rpow_add hx,Real.rpow_one,show X = u/v from hXV] at hR
    exact hR.trans ((show M*S.radius p*((u/v)^a*(u/v)) ≤ M*W/v from by
      calc
        _ = M*(S.radius p*u*X^a)/v := by rw [hXV]; ring
        _ ≤ _ := by gcongr))
  have hC0pos : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC1pos : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2pos : 0 ≤ C2 := by dsimp [C2]; positivity
  have hTail : 0 ≤ 64*M*W*C1 := by positivity
  have hc0' : C0 ≤ C := by dsimp only [C]; linarith
  have hc1' : 4*C1 ≤ C := by dsimp only [C]; linarith
  have hc2' : 16*C2+64*M*W*C1 ≤ C := by dsimp only [C]; linarith
  have hBcl := bcl_algebra (a := partialU D (partialV D S.phiEps) p)
    (b := partialU D (partialV D (partialV D S.phiEps)) p)
    (h := R) (j := 0) (d := 0) hP.1
  change nf (chart p) = partialU D S.phiEps p ∧
    partialV BE nf (chart p) = partialV D (partialU D S.phiEps) p/P ∧
    partialV BE (partialV BE nf) (chart p) =
      partialV D (partialV D (partialU D S.phiEps)) p/P^2 -
        R*partialV D (partialU D S.phiEps) p/P^3 at Hj
  refine ⟨?_,?_,?_⟩
  · rw [Hj.1]
    exact huE.trans (div_le_div_of_nonneg_right hc0' hu0.le)
  · rw [Hj.2.1,ec1]
    calc
      _ ≤ 4*|partialU D (partialV D S.phiEps) p| := hBcl.1
      _ ≤ 4*(C1*w1) := by gcongr
      _ = 4*C1*w1 := by ring
      _ ≤ C*w1 := by gcongr
      _ = _ := by dsimp [w1,u,X]; ring
  · rw [Hj.2.2,ec1,ec2]
    calc
      _ ≤ 16*|partialU D (partialV D (partialV D S.phiEps)) p|+
          64*|R| *|partialU D (partialV D S.phiEps) p| := hBcl.2.1
      _ ≤ 16*(C2*w2)+64*(M*W/v)*(C1*w1) := by gcongr
      _ = (16*C2+64*M*W*C1)*w2 := by
        calc
          _ = 16*C2*w2+64*M*W*C1*(w1/v) := by ring
          _ = _ := by rw [hw1]; ring
      _ ≤ C*w2 := by gcongr
      _ = _ := by dsimp [w2,u,X]; ring

end CriticalCollapse.RiEps
