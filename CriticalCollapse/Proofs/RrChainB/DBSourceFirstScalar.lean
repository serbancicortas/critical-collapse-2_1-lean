module

public import CriticalCollapse.Proofs.RrChainB.DBFirstScalarTransport
public import CriticalCollapse.Proofs.RrChainB.DBFirstScalarWave
public import CriticalCollapse.Proofs.RrChainB.DBSourceD0
public import CriticalCollapse.Proofs.RrChainB.CentreFullRange

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- RR-63-DB (RR-63D-64C1 §1.4): both first scalar difference jets
on the closed prescribed epsilon domain. The complete C export and D0
on the same fields supply the weighted transport; no I2 threshold is used. -/
theorem rr63Db_sourceFirstScalar {n : ℕ} {L theta : ℝ}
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
      let alpha := c^2*(c^2+1)
      let δ := 1+alpha/(2*c^2)-alpha
      ∀ p ∈ D,
        |partialU D f p| ≤ C*eps*|p.1|^(δ-4*theta) ∧
        |partialV D f p| ≤ C*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta +
          |p.1|^(δ-4*theta)) := by
  obtain ⟨K,hK,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨E,hE,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceD0 hn hL ht
  obtain ⟨B,hB,UB,hUB,hUB1,HB⟩ := Prio7.rr63Dc2_sourceNormalizedScalarBounds hn hL
  obtain ⟨G,hG,UG,hUG,_,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨UJ,hUJ,_,HJ⟩ := rr63Dc2J_fullAdmissibleRange hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨Q,hQ,UQ,hUQ,eQ,heQ,HQ⟩ := rr63Db_sourceMixedFromCBounds hn hL K theta hK.le ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  obtain ⟨US,hUS,HS⟩ := LocRi191.improveA3_small_rpow K 2 hK.le (by norm_num)
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith only [hnR]
  have hx : x = 1-1/(2*(n:ℝ)) := by dsimp [x]; field_simp
  have htX : theta ≤ (1-x)/20 := by
    rw [hx]
    exact ht.2.trans_eq (by field_simp; ring)
  have hx1 : x < 1 := by rw [hx]; linarith only [show 0 < 1/(2*(n:ℝ)) by positivity]
  have htop : x+theta < 1 := by linarith only [htX,hx1]
  obtain ⟨_,_,UR,hUR,eR,heR,HR⟩ :=
    rr63Dc2I2_sourceRadiusFromMixed hn hL (Q*theta⁻¹) theta (by positivity [ht.1]) ht.1 htop
  obtain ⟨UV,hUV,_,HV⟩ := rr63Dc2I2_backgroundRadiusUpper hn hL
  let U := min (min UC UD) (min (min UB UG) (min (min UJ UO) (min US (min UQ (min UR UV)))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min (min eC eD) (min (min eQ eR) (min (1/16:ℝ) eP))
  let M := Real.exp K*2*G*(9*W)
  let a := 6*K*B
  let b := 3*E*(|L| *M+1)/4
  let C := 1+a*(4*(n:ℝ)+1)+8*b+3*E
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨C,by dsimp [C]; positivity,U,lt_min (lt_min hUC hUD)
    (lt_min (lt_min hUB hUG) (lt_min (lt_min hUJ hUO.1) (lt_min hUS (lt_min hUQ (lt_min hUR hUV))))),
    e,lt_min (lt_min heC heD) (lt_min (lt_min heQ heR) (lt_min (by norm_num)
      (by dsimp [eP]; positivity))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D f alpha δ p hp
  have hUC' : U ≤ UC := (min_le_left _ _).trans (min_le_left _ _)
  have hUD' : U ≤ UD := (min_le_left _ _).trans (min_le_right _ _)
  have hUB' : U ≤ UB := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUG' : U ≤ UG := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hUJ' : U ≤ UJ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  have hUO' : U ≤ UO := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  have hUS' : U ≤ US := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hUQ' : U ≤ UQ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hUV' : U ≤ UV := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have heC' : e ≤ eC := (min_le_left _ _).trans (min_le_left _ _)
  have heD' : e ≤ eD := (min_le_left _ _).trans (min_le_right _ _)
  have heQ' : e ≤ eQ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have heR' : e ≤ eR := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have he16' : e ≤ 1/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heP' : e ≤ eP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ico (-T) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {T : ℝ} (h : e ≤ T) : eps ∈ Ioo 0 (min T (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hU1 := hUB'.trans hUB1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hepos := he.1
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (by linarith only [(rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    rw [show D = S.domainEps from rfl,hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP'))
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hO := HO c hc uIn (liftU hUO') eps (liftE he16')
  have hclosure : ∀ q ∈ D, q ∈ closure (interior D) := by
    rw [show D = S.domainEps from rfl,hdomE]
    exact hO.2.2
  have hΓ := HJ e c uIn eps hc (liftU hUJ') he S.OmegaSq S.radius S.phi
    S.OmegaEpsSq S.radiusEps S.phiEps (hdomB ▸ S.solution) (hdomB ▸ hdB)
    (hdomE ▸ S.solutionEps) (hdomE ▸ hdE)
  rw [← hdomE] at hΓ
  let d := c^2+theta
  let β := δ-2*theta
  have hδeq : δ = (1-c^2)*(3+2*c^2)/2 := by
    have hcn : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    dsimp [δ,alpha]
    field_simp [hcn]
    ring
  have htC : theta ≤ (1-c^2)/20 := by rw [hc]; exact htX
  have hβ0 : 0 ≤ β := by
    dsimp [β]
    rw [hδeq]
    nlinarith only [htC,hc1,mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg c)]
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    rw [hδeq]
    nlinarith only [hc0,hc1,ht.1,sq_nonneg (c^2)]
  have hd1 : d < 1 := by dsimp [d]; rw [hc]; exact htop
  have hd0 : 1/2 ≤ d := by dsimp [d]; linarith only [ht.1,hc0]
  have hmargin : 1 ≤ 4*(n:ℝ)*(1-d) := by
    have hdt : theta*(40*(n:ℝ)) ≤ 1 :=
      (le_div_iff₀ (show 0 < 40*(n:ℝ) by positivity)).mp ht.2
    have hcx : c^2*(2*(n:ℝ)) = 2*(n:ℝ)-1 := by rw [hc]; field_simp
    dsimp [d]
    nlinarith only [hdt,hcx]
  have hlogexp : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
    nlinarith only [htC,hc1,sq_nonneg (1-c^2)]
  have hC := HC c hc uIn (liftU hUC') eps (liftE heC') S hdomB hdomE hdB hdE
  have hD0 := HD c hc uIn (liftU hUD') eps (liftE heD') S hdomB hdomE hdB hdE
  have hBkg := HB U e hUB' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB
  obtain ⟨_,hgPos,hgBounds⟩ := HG c uIn hc hu.2 (huAbs.trans hUG') S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at hgPos hgBounds
  let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
  let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
  have hreg (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
  have hqU (q : ℝ × ℝ) (hq : q ∈ D) : |q.1| ≤ |uIn| := by
    have H := hreg q hq
    rw [abs_of_neg (H.2.1.trans_lt (uEps_neg he.1)),abs_of_neg hu.2]
    exact neg_le_neg H.1
  have hlog (q : ℝ × ℝ) (hq : q ∈ D) : |logarithmicGammaDifference g ge eps q| ≤ K*eps := by
    apply (hC q hq).2.1.trans
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (abs_nonneg _)
      ((hqU q hq).trans (huAbs.trans hU1)) hlogexp)
  have hmix := HQ c uIn eps hc (liftU hUQ') (liftE heQ') S hdomB hdomE hdB hdE
    (fun q hq => ⟨hlog q hq,(hC q hq).2.2.1,(hC q hq).2.2.2.2⟩)
  have hRad := HR c uIn eps hc (liftU hUR') (liftE heR') S hdomB hdomE hdB hdE
    (fun q hq => by simpa only [mul_assoc,mul_left_comm,mul_comm] using hmix q hq)
  have hCurve : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hgap (q : ℝ × ℝ) (hq : q ∈ D) : (q.2-q.1)/4 ≤ S.radiusEps q := by
    have H := rr63Dc2I2_epsilonRadiusLower hL.le hCurve hce (uEps_neg he.1) S hdomB hdomE
      rfl hdB hdE q hq
    linarith only [H.2, (hreg q hq).2.2.1]
  have hBgRad := HV c uIn hc hu.2 (huAbs.trans hUV') S.OmegaSq S.radius S.phi
    (hdomB ▸ LocRi191.gtContU_solution_two S.solution) (hdomB ▸ hdB)
  have hsmall := HS |uIn| ⟨abs_nonneg _,huAbs.trans hUS'⟩
  rw [Real.rpow_two] at hsmall
  have hWave (q : ℝ × ℝ) (hq : q ∈ D) (hlt : q.1 < q.2) :
      |partialU D (partialV D (fun z => Real.sqrt (S.radiusEps z)*f z)) q| ≤
        (a*eps)*Real.sqrt (S.radiusEps q)*|q.1/q.2|^d+
          (b*eps)*|q.1|^β/Real.sqrt (S.radiusEps q) := by
    have qr := hreg q hq
    obtain ⟨_,hComp,hGap,hVL,hVU,hUL,hUU,_⟩ := hRad q hq
    have hr := lt_of_lt_of_le (div_pos (sub_pos.mpr hlt) (by norm_num)) hGap
    have hrU := (hBgRad q (hdomB ▸ hsub hq)).2
    have hRpos : 0 < S.radiusEps q := lt_of_lt_of_le (div_pos (sub_pos.mpr hlt) (by norm_num)) (hgap q hq)
    have huq := qr.2.1.trans_lt (uEps_neg he.1)
    have hvq := qr.2.2.2.trans_lt (vCurveEps_neg c L eps q.1 hL hce huq)
    have hX : 1 ≤ |q.1/q.2| := by
      rw [abs_div,le_div_iff₀ (abs_pos.mpr hvq.ne),one_mul,abs_of_neg huq,abs_of_neg hvq]
      exact neg_le_neg qr.2.2.1
    have hrv0 : 0 < partialV D S.radiusEps q := by linarith only [hVL]
    have hrEcap : S.radiusEps q ≤ 3*S.radius q := by
      have ht := (hC q hq).2.2.2.2
      have hm : K*S.radius q*|q.1| ≤ 1 := by
        have h1 := mul_le_mul hrU (hqU q hq) (abs_nonneg _) (abs_nonneg _)
        have h2 := mul_le_mul_of_nonneg_right (hqU q hq) (abs_nonneg uIn)
        have h3 : S.radius q*|q.1| ≤ |uIn|^2 := by nlinarith only [h1,h2]
        have h4 := mul_le_mul_of_nonneg_left h3 hK.le
        nlinarith only [h4,hsmall]
      have heK := mul_le_mul hm he1 he.1.le zero_le_one
      have heKr := mul_le_mul_of_nonneg_right heK hr.le
      have hτ := (le_abs_self _).trans ht
      change S.radiusEps q-S.radius q ≤ _ at hτ
      nlinarith only [heKr,hτ,hr.le]
    have hsmallW := HW c eps uIn hc he.1 he16 hu1 q qr (S.radius q) hr.le hrU
    have hsw : (S.radiusEps q)^2*|q.1/q.2|^(c^2) ≤ 9*W := by
      have hs := pow_le_pow_left₀ hRpos.le hrEcap 2
      have ht := mul_le_mul_of_nonneg_right hs
        (Real.rpow_nonneg (abs_nonneg (q.1/q.2)) (c^2))
      have hp : 0 ≤ 2-c^2*(c^2+1) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
      have h1 := Real.rpow_le_one (abs_nonneg uIn) (huAbs.trans hU1) hp
      have h2 := mul_le_of_le_one_right hW.le h1
      nlinarith only [ht,hsmallW.trans h2]
    have hge : 0 < ge q := div_pos (hsE.2.2.2.2.2.1 q hq) hrv0
    have hEq : S.OmegaEpsSq q = ge q*partialV D S.radiusEps q :=
      (div_mul_cancel₀ _ hrv0.ne').symm
    have hLapse := rr63Db_weightedWaveLapse (hgPos q (hsub hq)) hge hX (sq_nonneg c)
      hG (show 0 ≤ 9*W by positivity) hK.le ⟨he.1.le,he1⟩
      ((le_abs_self _).trans (hgBounds q (hsub hq)).1) (hlog q hq) hEq
      (hVU.trans (by norm_num)) hsw
    obtain ⟨Hfu,Hfv,Hfuv,_⟩ := hBkg q hq hr
    obtain ⟨_,_,Hdv,Hdu,Hdr⟩ := hC q hq
    have Hu : |partialU D S.radiusEps q| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hUU],
        by linarith only [hUL]⟩
    have Hv : |partialV D S.radiusEps q| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hVL],hVU.trans (by norm_num)⟩
    exact rr63Db_firstScalarWaveFromBounds hsB hsE he.1.le hK.le hB0 hE.le hM hd0 hq
      qr.2.2.1 hvq hr hrU ((div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mp hComp |>.trans_eq (by ring)) hRpos Hu Hv hLapse
      (hD0 q hq) Hdr Hdu Hdv Hfu Hfv Hfuv
  have hpR := hreg p hp
  have hpup : |p.1| ≤ 1 := (hqU p hp).trans (huAbs.trans hU1)
  have hpPow : |p.1|^β ≤ |p.1|^(δ-4*theta) :=
    Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr (hpR.2.1.trans_lt (uEps_neg he.1)).ne) hpup
      (by dsimp [β]; linarith only [ht.1])
  by_cases huvp : p.1 = p.2
  · have hpp : p = (p.1,p.1) := Prod.ext rfl huvp.symm
    obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := hΓ.2 p.1 ⟨hpR.1,hpR.2.1⟩
    have hjU := hjet 1 0 (by norm_num)
    have hjV := hjet 0 1 (by norm_num)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hjU hjV
    rw [hpp,hjU,hjV,abs_zero]
    constructor <;> dsimp only [C] <;> positivity
  · have hTransport := rr63Db_firstScalarOffCenter S hdomE hsub hce hL he.1
      (d := d) (δ := β) (A := a*eps) (B := b*eps) (E := (3*E/2)*eps)
      ⟨by linarith only [hd0],hd1⟩ hβ0 (by positivity) (by positivity) (by positivity)
      hdE hclosure hgap
      (fun q hq => by
        obtain ⟨_,_,_,hVL,hVU,hUL,hUU,_⟩ := hRad q hq
        exact ⟨⟨hVL,hVU⟩,⟨hUL,hUU⟩⟩)
      (fun q hq => (hD0 q hq).trans (by
        calc
          _ ≤ E*eps*(3*S.radiusEps q)*|q.1|^β := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (((div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mp (hRad q hq).2.1).trans_eq
                  (by ring)) (by positivity))
              (Real.rpow_nonneg (abs_nonneg _) _)
          _ = _ := by ring))
      hWave p hp (lt_of_le_of_ne hpR.2.2.1 huvp)
    have hpLin : |p.1| ≤ |p.1|^(δ-4*theta) := by
      refine (Real.rpow_one |p.1|).symm.le.trans ?_
      exact Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr (hpR.2.1.trans_lt (uEps_neg he.1)).ne) hpup
        (by dsimp [β] at hβ1; linarith only [hβ1,ht.1])
    have hCoef : (a*eps)/(1-d) ≤ a*eps*(4*(n:ℝ)) := by
      apply (div_le_iff₀ (sub_pos.mpr hd1)).2
      have H := mul_le_mul_of_nonneg_left hmargin (show 0 ≤ a*eps by positivity)
      nlinarith only [H]
    have hU0 := hTransport.1.trans (add_le_add
      (mul_le_mul hCoef hpLin (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hpPow (by positivity : 0 ≤ 8*(b*eps)+(3*E/2)*eps)))
    have hV0 := hTransport.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hpPow (by positivity : 0 ≤ 8*(b*eps)+(3*E/2)*eps)))
    have hWeight : |p.1/p.2|^d*|p.1| =
        |p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta := by
      have hu0 := abs_pos.mpr (hpR.2.1.trans_lt (uEps_neg he.1)).ne
      have hv0 := abs_pos.mpr (hpR.2.2.2.trans_lt
        (vCurveEps_neg c L eps p.1 hL hce (hpR.2.1.trans_lt (uEps_neg he.1)))).ne
      dsimp only [d]
      rw [Real.rpow_add (abs_pos.mpr (div_ne_zero (abs_ne_zero.mp hu0.ne')
        (abs_ne_zero.mp hv0.ne'))),Real.rpow_add hu0,Real.rpow_one,
        show |p.1/p.2|^(c^2) = |p.1|^(c^2)*|p.2|^(-c^2) by
          rw [abs_div,Real.div_rpow hu0.le hv0.le,Real.rpow_neg hv0.le,div_eq_mul_inv]]
      ring
    refine ⟨hU0.trans ?_,hV0.trans ?_⟩
    · dsimp only [C]
      nlinarith only [mul_nonneg (show 0 ≤ 1+a+3*E/2 by positivity)
        (show 0 ≤ eps*|p.1|^(δ-4*theta) by positivity)]
    · let V := |p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta
      have hVeq : (a*eps)*|p.1/p.2|^d*|p.1| = a*eps*V := by
        rw [mul_assoc,hWeight]
      rw [hVeq]
      change _ ≤ C*eps*(V+|p.1|^(δ-4*theta))
      dsimp only [C]
      nlinarith only [mul_nonneg (show 0 ≤ 1+a*(4*(n:ℝ))+8*b+3*E by positivity)
        (show 0 ≤ eps*V by dsimp [V]; positivity),
        mul_nonneg (show 0 ≤ 1+a*(4*(n:ℝ)+1)+3*E/2 by positivity)
          (show 0 ≤ eps*|p.1|^(δ-4*theta) by positivity)]

end CriticalCollapse.RrChainB
