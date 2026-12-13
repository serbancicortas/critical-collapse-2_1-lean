module

public import CriticalCollapse.Proofs.RrChainB.I2UniformContract
public import CriticalCollapse.Proofs.RrChainB.GammaFirstClosure

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-DB, clause Dl1 (RR-63D-64C1 §1.5): the pointwise quadratic
terms of the logarithmic equation are bounded by the first radius
differences and the improved outgoing scalar jet. -/
theorem rr63Db_logJetMajorant {r re rv rve u v P b A eps B K T W : ℝ}
    (hr : 0 ≤ r) (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hP : 0 ≤ P)
    (hru : r ≤ u) (hre0 : 0 ≤ re) (hre : re ≤ 3*r)
    (hrv : 1/4 ≤ rv) (hrve : 1/4 ≤ rve) (he : eps ∈ Icc (0:ℝ) 1)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hT : 0 ≤ T) (hW : 0 ≤ W) (hsmall : r^2*P ≤ W)
    (hrD : |re-r| ≤ K*eps*r^2*u) (hrvD : |rve-rv| ≤ K*eps*r^2*P)
    (hb : |b| ≤ B*u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2))
    (hA : |A| ≤ T*eps*r^2*P*u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)) :
    |re/rve*(b+A)^2-r/rv*b^2| ≤
      (16*K*B^2*(1+W)+24*B*T*W+12*T^2*W^2)*eps/v := by
  have he0 : 0 ≤ eps := he.1
  let S := u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSS : S^2 = u⁻¹*v⁻¹ := by
    dsimp only [S]
    rw [mul_pow,← Real.rpow_mul_natCast hu.le,← Real.rpow_mul_natCast hv.le]
    norm_num
    rw [Real.rpow_neg_one,Real.rpow_neg_one]
  have hT' : |A| ≤ T*eps*(r^2*P)*S := hA.trans_eq (by dsimp [S]; ring)
  have hAW : |A| ≤ T*eps*W*S := hT'.trans (by gcongr)
  have hAB : r*|A| *S ≤ T*eps*W*v⁻¹ := by
    calc
      r*|A| *S ≤ r*(T*eps*W*S)*S := by gcongr
      _ = T*eps*W*(r*u⁻¹)*v⁻¹ := by
        calc
          _ = T*eps*W*r*S^2 := by ring
          _ = _ := by rw [hSS]; ring
      _ ≤ T*eps*W*v⁻¹ := by
        have hrat : r*u⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_one hu]; exact hru
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrat (show 0 ≤ T*eps*W by positivity)) (inv_pos.mpr hv).le
  have hA2 : r*A^2 ≤ T^2*eps*W^2*v⁻¹ := by
    calc
      _ = r*|A|^2 := by rw [sq_abs]
      _ ≤ (T*eps*W)*(r*|A| *S) := by
        have H := mul_le_mul_of_nonneg_right hAW (mul_nonneg hr (abs_nonneg A))
        nlinarith only [H]
      _ ≤ (T*eps*W)*(T*eps*W*v⁻¹) := by gcongr
      _ = T^2*eps*W^2*v⁻¹*eps := by ring
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left he.2 (show 0 ≤ T^2*eps*W^2*v⁻¹ by positivity)
  have hR2 : r^2 ≤ 1 := pow_le_one₀ hr (hru.trans hu1)
  have hR0 := rr63C_logDerivativeMajorant (A := A) hr hu hv hP hru hre0 hre hrv hrve he.1 hK hB hrD hrvD hb
  calc
    _ ≤ 16*K*B^2*(eps*r^2*v⁻¹+eps*r^2*P*v⁻¹)+24*B*(r*|A| *S)+12*(r*A^2) :=
      hR0.trans_eq (by dsimp only [S]; ring)
    _ ≤ 16*K*B^2*(eps*1*v⁻¹+eps*W*v⁻¹)+24*B*(T*eps*W*v⁻¹)+12*(T^2*eps*W^2*v⁻¹) := by
      have h1 : eps*r^2*v⁻¹ ≤ eps*1*v⁻¹ := by gcongr
      have h2 : eps*r^2*P*v⁻¹ ≤ eps*W*v⁻¹ := by
        calc
          _ = eps*(r^2*P)*v⁻¹ := by ring
          _ ≤ _ := by gcongr
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
          (mul_le_mul_of_nonneg_left hAB (by positivity)))
        (mul_le_mul_of_nonneg_left hA2 (by norm_num))
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- RR-63-DB, clause Dl1 (RR-63D-64C1 §1.5): the actual
logarithmic gamma difference obeys the source bound on the prescribed
fields. All cutoffs are fixed before the cone. The absorption threshold
used to obtain an internal scalar estimate is discharged for every
cone in the chosen range. -/
theorem rr63Db_sourceLogJet {n : ℕ} {L theta : ℝ}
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
      let g := fun q => S.OmegaSq q/partialV D S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let dl := logarithmicGammaDifference g ge eps
      ∀ p ∈ D, |partialV D dl p| ≤ C*eps/|p.2| := by
  obtain ⟨K,hK,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨UI,hUI,eI,heI,A,hA,C2,hC2,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨B,hB,UB,hUB,hUB1,HB⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  let Q := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hQ0 : 0 < Q := div_pos (by linarith only [hnR]) (by positivity)
  have hQden : Q*(2*(n:ℝ)) = 2*(n:ℝ)-1 := by dsimp [Q]; field_simp
  have htden := (le_div_iff₀ (show 0 < 40*(n:ℝ) by positivity)).mp ht.2
  have hQt : Q+theta < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
    nlinarith only [hQden,htden]
  have hQexp : 0 < 2-Q*(Q+1) := by
    nlinarith only [mul_pos (show 0 < 1-Q by linarith only [ht.1,hQt])
      (show 0 < Q+2 by positivity)]
  obtain ⟨UL,hUL,HL⟩ := LocRi191.improveA3_small_rpow C2 (2-Q*(Q+1)) hC2.le hQexp
  let UR := min (1/(K+1)) UL
  let U := min UC (min UI (min UB UR))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eC (min eI (min (1/16) eP))
  let T := A*theta⁻¹
  let C := 1+(16*K*B^2*(1+W)+24*B*T*W+12*T^2*W^2)
  have hT : 0 ≤ T := mul_nonneg hA.le (inv_pos.mpr ht.1).le
  refine ⟨C,by dsimp only [C]; positivity,U,
    lt_min hUC (lt_min hUI (lt_min hUB (lt_min (by positivity) hUL))),
    e,lt_min heC (lt_min heI (lt_min (by norm_num) (by dsimp [eP]; positivity))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D g ge dl p hp
  have hUB' : U ≤ UB := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hU1 : U ≤ 1 := hUB'.trans hUB1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have he16' : e ≤ 1/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heP' : e ≤ eP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans he16'
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have liftU {J : ℝ} (hJ : U ≤ J) : uIn ∈ Ico (-J) 0 :=
    ⟨by linarith only [hu.1,hJ],hu.2⟩
  have liftE {b : ℝ} (hb : e ≤ b) : eps ∈ Ioo 0 (min b (eps1 uIn)) :=
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le hb) (he.2.trans_le (min_le_right _ _))⟩
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) := by
    have H := HL |uIn| ⟨abs_nonneg _, hcut.trans (hUR'.trans (min_le_right _ _))⟩
    rw [hc]
    dsimp only [Q] at H
    apply (le_div_iff₀ (show 0 < 2*C2 by positivity)).2
    nlinarith only [H]
  have hC := HC c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hdomB hdomE hdB hdE p hp
  have hA' := (HI c hc uIn (liftU ((min_le_right _ _).trans (min_le_left _ _)))
    hsmall eps (liftE ((min_le_right _ _).trans (min_le_left _ _))) S hdomB hdomE hdB hdE p hp).2.2.1
  have hB' := HB U e hUB' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB p hp
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (by linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    rw [show D = S.domainEps from rfl,hdomE,hdomB]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1
      ((he.2.trans_le (min_le_left _ _)).le.trans heP')
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpu := hpR.2.1.trans_lt (uEps_neg he.1)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have huabs : |p.1| ≤ |uIn| := by rw [abs_of_neg hpu,abs_of_neg hu.2]; linarith only [hpR.1]
  let s := c^2+theta
  let P := |p.1/p.2|^s
  let r := S.radius p
  let re := S.radiusEps p
  let rv := partialV D S.radius p
  let rve := partialV D S.radiusEps p
  let b := partialV D (fun z => (1-eps)*S.phi z) p
  let a := partialV D (scalarDifference S.phi S.phiEps eps) p
  have hr : 0 ≤ r := hB'.2.2.2.2.1
  have hru : r ≤ |p.1| := hB'.2.2.2.2.2.1
  have hrve : 1/4 ≤ rve :=
    (by norm_num : (1/4 : ℝ) ≤ 1/2).trans
      (rr63Dc2I2_epsilonRadiusLower hL.le
        (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num))
        hce (uEps_neg he.1) S hdomB hdomE rfl hdB hdE p hp).1
  have hrv : 1/4 ≤ rv := (by norm_num : (1/4:ℝ) ≤ 1/2).trans hB'.2.2.2.2.2.2.1
  have hδr : |re-r| ≤ K*eps*r^2*|p.1| := hC.2.2.2.2
  have hδrv : |rve-rv| ≤ K*eps*r^2*P := by
    have H := hC.2.2.1
    change |partialV D (radiusDifference S.radius S.radiusEps) p| ≤ _ at H
    rw [show partialV D (radiusDifference S.radius S.radiusEps) p = rve-rv from
      partialV_sub (S.solutionEps.2.1 p hp)
        (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) p hp)
        ((S.solution.2.2.2.1.mono hsub).differentiableOn (by norm_num) p hp)] at H
    exact H
  have hUpos : 0 < |p.1| := abs_pos.mpr hpu.ne
  have hVpos : 0 < |p.2| := abs_pos.mpr hpv.ne
  have huone : |p.1| ≤ 1 := (huabs.trans hcut).trans hU1
  have hre : re ≤ 3*r := by
    have huK := hcut.trans (hUR'.trans (min_le_left _ _))
    have H := (le_div_iff₀ (show 0 < K+1 by positivity)).mp huK
    have hKr : K*r ≤ 1 := by
      have Hr := mul_le_mul_of_nonneg_left (hru.trans huabs) hK.le
      nlinarith only [H,Hr,abs_nonneg uIn]
    have hE0 := mul_nonneg he.1.le (abs_nonneg p.1)
    have hE1 : eps*|p.1| ≤ 1 := by
      simpa only [one_mul] using mul_le_mul he1 huone (abs_nonneg _) zero_le_one
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul hKr hE1 hE0 zero_le_one) hr
    simp only [one_mul] at hprod
    have h := (le_abs_self (re-r)).trans hδr
    nlinarith only [hprod,h,hr]
  have hs1 : s ≤ 1 := by dsimp [s]; rw [hc]; exact hQt.le
  have hs0 : c^2 ≤ s := le_add_of_nonneg_right ht.1.le
  have hWeight := HW c eps uIn s hc hs0 hs1 he.1 he16 hu1 p hpR r hr hru
  have hPower : 0 ≤ 2-s*(s+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs1)
      (show 0 ≤ s+2 by linarith only [sq_nonneg c,hs0])]
  have hW' : r^2*P ≤ W := hWeight.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.rpow_le_one (abs_nonneg uIn) (hcut.trans hU1) hPower) hW.le)
  have hφ := (S.solution.2.2.2.2.1.mono hsub).differentiableOn (by norm_num) p hp
  have hb' : |b| ≤ B*|p.1|^(-(1:ℝ)/2)*|p.2|^(-(1:ℝ)/2) := by
    dsimp only [b]
    rw [GT03.partialV_const_mul (1-eps) (S.solutionEps.2.1 p hp) hφ,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    calc
      _ ≤ 1*(B*|p.1*p.2|^(-1/2:ℝ)) :=
        mul_le_mul (by linarith only [he.1]) hB'.2.1 (abs_nonneg _) (by norm_num)
      _ = _ := by rw [one_mul,abs_mul,Real.mul_rpow hUpos.le hVpos.le,mul_assoc]
  have hPsplit : P = |p.1|^s*|p.2|^(-s) := by
    dsimp only [P]
    rw [abs_div,Real.div_rpow hUpos.le hVpos.le,div_eq_mul_inv,Real.rpow_neg hVpos.le]
  have hZ : |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) =
      P*|p.1|^(-(1:ℝ)/2)*|p.2|^(-(1:ℝ)/2) := by
    have h1 : c^2-1/2+theta = s+(-(1:ℝ)/2) := by dsimp [s]; ring
    have h2 : -c^2-1/2-theta = -s+(-(1:ℝ)/2) := by dsimp [s]; ring
    rw [h1,h2,Real.rpow_add hUpos,Real.rpow_add hVpos,hPsplit]
    ring
  have ha' : |a| ≤ T*eps*r^2*P*|p.1|^(-(1:ℝ)/2)*|p.2|^(-(1:ℝ)/2) := by
    change |a| ≤ A*eps*theta⁻¹*r^2*(|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) at hA'
    rw [hZ] at hA'
    exact hA'.trans_eq (by dsimp only [T]; ring)
  have H := rr63Db_logJetMajorant hr hUpos huone hVpos (Real.rpow_nonneg (abs_nonneg _) _)
    hru (hdE.1 p hp).1 hre hrv hrve ⟨he.1.le,he1⟩ (zero_le_one.trans hB) hK.le hT hW.le hW' hδr hδrv hb' ha'
  have haEq : a = partialV D S.phiEps p-b :=
    partialV_sub (S.solutionEps.2.1 p hp)
      (S.solutionEps.2.2.2.2.1.differentiableOn (by norm_num) p hp)
      ((contDiffOn_const.mul (S.solution.2.2.2.2.1.mono hsub)).differentiableOn (by norm_num) p hp)
  have hsum : partialV D S.phiEps p = b+a := by linarith only [haEq]
  have heq := ((Prio7.rrF1D_sourceContract hn hL hc hU1 he16' heP' uIn hu eps he
    S hdomB hdomE hdB hdE).1 p hp).2.1
  change partialV D dl p = (re/rve-r/rv)*(partialV D S.phiEps p)^2+
    (r/rv)*a*(partialV D S.phiEps p+b) at heq
  rw [hsum] at heq
  have heq' : partialV D dl p = re/rve*(b+a)^2-r/rv*b^2 := by rw [heq]; ring
  rw [heq']
  apply H.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) he.1.le) hVpos.le

/-- RR-63-E (P63–65-RERUNS §3.5): zeroth and first outgoing
gamma differences on the prescribed Region I solution. The logarithmic
remainder and its outgoing derivative follow from the closed C bootstrap
and the Db logarithmic jet bound, with uniform constants before all
source fields. -/
theorem rr63E_sourceContract {n : ℕ} {L theta : ℝ}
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
      let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      ∀ p ∈ D,
        |ge p-g p| ≤ C*eps*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV D (fun q => ge q-g q) p| ≤
          C*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta) := by
  obtain ⟨BC,hBC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨BD,hBD,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceLogJet hn hL ht
  obtain ⟨B,hB,UB,hUB,hUB1,HB⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨eW,heW,heW16,HW⟩ := RrChainA.rrP_regionWidths hn hL
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let U := min UC (min UD UB)
  let e := min eC (min eD (min eW eP))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨C,hC,H⟩ := rr63E_firstGammaClosure B B BC BD (4*Real.log 2) hB0 hB0 hBC.le hBD.le
  refine ⟨C*theta⁻¹,mul_pos hC (inv_pos.mpr ht.1),U,lt_min hUC (lt_min hUD hUB),
    e,lt_min heC (lt_min heD (lt_min heW (by dsimp [eP]; positivity))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D g ge p hp
  have hUB' : U ≤ UB := (min_le_right _ _).trans (min_le_right _ _)
  have hU1 : U ≤ 1 := hUB'.trans hUB1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have huB : |uIn| ≤ UB := by rw [abs_of_neg hu.2]; linarith only [hu.1,hUB']
  have heW' : eps ≤ eW :=
    he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have heP' : eps ≤ eP :=
    he.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have he16 : eps ≤ 1/16 := heW'.trans heW16
  have liftU {J : ℝ} (hJ : U ≤ J) : uIn ∈ Ico (-J) 0 :=
    ⟨by linarith only [hu.1,hJ],hu.2⟩
  have liftE {b : ℝ} (hb : e ≤ b) : eps ∈ Ioo 0 (min b (eps1 uIn)) :=
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le hb) (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hsub : D ⊆ S.domain := by
    rw [show D = S.domainEps from rfl,hdomE,hdomB]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 heP'
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  obtain ⟨hg,hgpos,Hbg⟩ := HB c uIn hc hu.2 huB S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at hg hgpos Hbg
  obtain ⟨hge,hgepos⟩ := rr63E_actualGammaRegularity hL.le hce (uEps_neg he.1) S hdomE rfl hdE
  obtain ⟨huP,hvP,_,_,hUone,_,_,hwidth⟩ := HW c eps uIn hc he.1 heW' hu1 p (hdomE ▸ hp)
  have hV : 0 < |p.2| := abs_pos.mpr hvP.ne
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div,le_div_iff₀ hV,one_mul,abs_of_neg huP,abs_of_neg hvP]
    exact neg_le_neg (hdomE ▸ hp : p ∈ regionIEps uIn (uEps eps) c L eps).2.2.1
  have hWidth : eps*Real.log |p.1/p.2| ≤ 4*Real.log 2 := by
    simpa only [abs_div] using hwidth
  obtain ⟨hgamma,hlog,hlogv⟩ := Hbg p (hsub hp)
  have hlogReg : ContDiffOn ℝ 3 (fun q => Real.log (g q)) S.domain :=
    hg.log (fun q hq => (hgpos q hq).ne')
  have hlogvD : |partialV D (fun q => Real.log (g q)) p| ≤ B/|p.2| := by
    rw [Model2.partialV_subset hsub S.solutionEps.2.1 hp
      (hlogReg.differentiableOn (by norm_num) p (hsub hp))]
    exact hlogv
  have htheta : theta ≤ (1-c^2)/20 := by
    have heq : 1/(40*(n:ℝ)) = (1-c^2)/20 := by rw [hc]; field_simp; ring
    exact ht.2.trans_eq heq
  have ht1 : theta ≤ 1 := by nlinarith only [htheta,sq_nonneg c]
  have hexp : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
    nlinarith only [htheta,hc1,sq_nonneg (1-c^2)]
  have hell : |logarithmicGammaDifference g ge eps p| ≤ BC*eps := by
    have H := (HC c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
      S hdomB hdomE hdB hdE p hp).2.1
    exact H.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (abs_nonneg _) hUone hexp) (mul_nonneg hBC.le he.1.le))
  let gD := fun q => S.OmegaSq q/partialV D S.radius q
  have hEq : EqOn (logarithmicGammaDifference gD ge eps) (logarithmicGammaDifference g ge eps) D := by
    intro q hq
    have hr := (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))
    have hVeq := Model2.partialV_subset hsub S.solutionEps.2.1 hq hr
    dsimp only [logarithmicGammaDifference,gD,g]
    rw [hVeq]
  have hellv := HD c hc uIn (liftU ((min_le_right _ _).trans (min_le_left _ _)))
    eps (liftE ((min_le_right _ _).trans (min_le_left _ _))) S hdomB hdomE hdB hdE p hp
  change |partialV D (logarithmicGammaDifference gD ge eps) p| ≤ BD*eps/|p.2| at hellv
  rw [partialV_congr hEq hp] at hellv
  have H' := H theta eps |p.1/p.2| |p.2| (c^2) ⟨ht.1,ht1⟩
    ⟨he.1.le,he16.trans (by norm_num)⟩ hX hV hWidth D g ge S.solutionEps.2.1
    ((hg.mono hsub).of_le (by norm_num)) (hge.of_le (by norm_num))
    (fun q hq => hgpos q (hsub hq)) hgepos p hp hgamma hlog hlogvD hell hellv
  simpa only [mul_assoc] using H'

end CriticalCollapse.RrChainB
