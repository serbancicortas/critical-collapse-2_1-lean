module

public import CriticalCollapse.Proofs.Prio7.SourceGammaSharp
public import CriticalCollapse.Proofs.Prio7.SourceOutgoingChart
public import CriticalCollapse.Proofs.Prio7.OutgoingRadiusBoundary
public import CriticalCollapse.Proofs.Prio7.OutgoingRadiusRecovery
public import CriticalCollapse.Proofs.Prio7.CommutedRadiusSource

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainB

private theorem rr63Db_sourceRadiusTransportBound {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ B ≥ 0, ∃ F ≥ 0, ∃ uRR > 0, uRR ≤ 1/2 ∧ ∃ epsRR > 0,
      epsRR ≤ 1/16 ∧ epsRR ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) ∧ ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let dr := radiusDifference S.radius S.radiusEps
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      ∀ p ∈ D,
        |ge p| ≤ B*|p.1/p.2|^(c^2) ∧ |S.radiusEps p| ≤ 3*S.radius p ∧
        partialV D S.radiusEps p ∈ Icc (1/4) (3/4) ∧
        |partialU D (partialV D (partialV D dr)) p -
          (L/2)*ge p*S.radiusEps p*partialV D (partialV D dr) p| ≤
          F*(eps*theta⁻¹)*|p.1/p.2|^(c^2+1+theta) := by
  obtain ⟨BC,hBC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨BG,hBG,UG,hUG,hUG1,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨BD,hBD,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceGammaSharp hn hL ht
  obtain ⟨BR,hBR,UR,hUR,_,HR⟩ := rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨UV,hUV,eV,heV,_,HV⟩ := rr63B_sourceOutgoingChart hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨eW,heW,heW16,HW⟩ := RrChainA.rrP_regionWidths hn hL
  obtain ⟨W,hW,HS⟩ := rr63Dc2I2_actualSmallWeight hn hL
  obtain ⟨UT,hUT,HT⟩ := LocRi191.improveA3_small_rpow BC 2 hBC.le (by norm_num)
  let U := min UC (min UG (min UD (min UR (min UV (min UO UT)))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eC (min eD (min eV (min eW eP)))
  let G := Real.exp ((BC+2*BG)*(1+4*Real.log 2))*BG
  let B := BG+BG^2+BC+BD+BR+G
  let F := (|L|/2)*(4*B+12*B^2*W+B^3*W^2)
  have hBG0 : 0 ≤ BG := zero_le_one.trans hBG
  have hBR0 : 0 ≤ BR := zero_le_one.trans hBR
  have hB : 0 ≤ B := by dsimp [B,G]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨B,hB,F,hF,U,
    lt_min hUC (lt_min hUG (lt_min hUD (lt_min hUR (lt_min hUV (lt_min hUO.1 hUT))))),
    ?_,e,lt_min heC (lt_min heD (lt_min heV (lt_min heW (by dsimp [eP]; positivity)))),?_,?_,?_⟩
  · exact ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))).trans hUO.2
  · exact ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))).trans heW16
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D dr ge p hp
  have hU : U ≤ UC ∧ U ≤ UG ∧ U ≤ UD ∧ U ≤ UR ∧ U ≤ UV ∧ U ≤ UO ∧ U ≤ UT := by
    dsimp [U]
    exact ⟨min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  obtain ⟨hUC',hUG',hUD',hUR',hUV',hUO',hUT'⟩ := hU
  have heCuts : e ≤ eC ∧ e ≤ eD ∧ e ≤ eV ∧ e ≤ eW ∧ e ≤ eP := by
    dsimp [e]
    exact ⟨min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨heC',heD',heV',heW',heP'⟩ := heCuts
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hu1 : -1 ≤ uIn := by linarith only [neg_abs_le uIn,hcut.trans (hUG'.trans hUG1)]
  have he16' : e ≤ 1/16 := heW'.trans heW16
  have he16 : eps ≤ 1/16 := (liftE he16').2.le.trans (min_le_left _ _)
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have ht0 := ht.1
  have he0 := he.1
  have ht1 : theta ≤ 1 := by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact ht.2.trans ((div_le_one (by positivity)).2 (by linarith only [hnR]))
  have hti : 1 ≤ theta⁻¹ := (one_le_inv₀ ht.1).mpr ht1
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (by linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have heP0 := (liftE heP').2.le.trans (min_le_left _ _)
  have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
  have hsub : D ⊆ S.domain := by
    rw [hdomB,hDreg]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 heP0
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have horder := HO c hc uIn (liftU hUO') eps (liftE he16')
  have hpi : ∀ q ∈ D, q ∈ closure (interior D) := by rw [hDreg]; exact horder.2.2
  have hR := HR U e hUR' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB
  have hV := HV c hc uIn (liftU hUV') eps (liftE heV') S hdomB hdomE hdB hdE
  have hC := HC c hc uIn (liftU hUC') eps (liftE heC') S hdomB hdomE hdB hdE
  have hDiff := HD c hc uIn (liftU hUD') eps (liftE heD') S hdomB hdomE hdB hdE
  obtain ⟨gReg,gPos,gBounds⟩ := HG c uIn hc hu.2 (hcut.trans hUG') S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at gReg gPos gBounds
  let gB := fun q => S.OmegaSq q/partialV S.domain S.radius q
  let g := fun q => S.OmegaSq q/partialV D S.radius q
  have geq : EqOn g gB D := by
    intro q hq
    dsimp [g,gB]
    rw [Model2.partialV_subset hsub hsE.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))]
  have geReg : ContDiffOn ℝ 3 ge D := by
    apply hsE.2.2.1.div (contDiffOn_partialV (n := 3) hsE.2.2.2.1 hsE.2.1)
    intro q hq
    exact ne_of_gt (by linarith only [(hV q hq).1.1])
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hBg : BG ≤ B := by dsimp [B]; nlinarith only [hG0,sq_nonneg BG,hBC,hBD,hBR0]
  have hBg2 : BG^2 ≤ B := by dsimp [B,G]; linarith only [hBG0,hBC,hBD,hBR0,show 0 ≤ Real.exp ((BC+2*BG)*(1+4*Real.log 2))*BG by positivity]
  have hBD' : BD ≤ B := by dsimp [B,G]; linarith only [hBG0,sq_nonneg BG,hBC,hBR0,show 0 ≤ Real.exp ((BC+2*BG)*(1+4*Real.log 2))*BG by positivity]
  have hBC' : BC ≤ B := by dsimp [B,G]; linarith only [hBG0,sq_nonneg BG,hBD,hBR0,show 0 ≤ Real.exp ((BC+2*BG)*(1+4*Real.log 2))*BG by positivity]
  have hBR' : BR ≤ B := by dsimp [B,G]; linarith only [hBG0,sq_nonneg BG,hBC,hBD,show 0 ≤ Real.exp ((BC+2*BG)*(1+4*Real.log 2))*BG by positivity]
  have hG' : G ≤ B := by dsimp [B]; linarith only [hBG0,sq_nonneg BG,hBC,hBD,hBR0]
  have hsrc (q : ℝ × ℝ) (hq : q ∈ D) :
      let X := |q.1/q.2|
      let k := (L/2)*ge q*S.radiusEps q
      |ge q| ≤ B*X^(c^2) ∧ |S.radiusEps q| ≤ 3*S.radius q ∧
      |partialU D (partialV D (partialV D dr)) q-k*partialV D (partialV D dr) q| ≤
        F*(eps*theta⁻¹)*X^(c^2+1+theta) := by
    intro X k
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
    obtain ⟨hqU,hqV,_,_,hq1,_,_,hw⟩ := HW c eps uIn hc he.1
      ((liftE heW').2.le.trans (min_le_left _ _)) hu1 q hqR
    have hv := abs_pos.mpr hqV.ne
    have hX : 1 ≤ X := by
      dsimp [X]
      rw [abs_div,le_div_iff₀ hv,one_mul,abs_of_neg hqU,abs_of_neg hqV]
      exact neg_le_neg hqR.2.2.1
    obtain ⟨_,_,_,_,hr,hrU,rvL,rvU,_,_,_,hrvv,_⟩ := hR q hq
    obtain ⟨hg,hlog,hlogv⟩ := gBounds q (hsub hq)
    obtain ⟨_,hEll,hdrv,_,hdr⟩ := hC q hq
    have hSmall := HS c eps uIn hc he.1 he16 hu1 q hqR |q.1| (abs_nonneg _) le_rfl
    have hpow : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
      have htheta : theta ≤ (1-c^2)/20 := by
        have heq : 1/(40*(n:ℝ)) = (1-c^2)/20 := by rw [hc]; field_simp; ring
        exact ht.2.trans_eq heq
      nlinarith only [htheta,hc1,sq_nonneg (1-c^2)]
    have hEll' : |logarithmicGammaDifference gB ge eps q| ≤ BC*eps := hEll.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (abs_nonneg _) hq1 hpow) (mul_nonneg hBC.le he.1.le))
    have hge0 : 0 < ge q := div_pos (hsE.2.2.2.2.2.1 q hq)
      (by linarith only [(hV q hq).1.1])
    have hgv : |partialV D g q| ≤ BG^2*X^(c^2)/|q.2| := by
      rw [partialV_congr geq hq]
      have hgR := gReg.differentiableOn (by norm_num) q (hsub hq)
      have hp0 := gPos q (hsub hq)
      rw [Model2.partialV_subset hsub hsE.2.1 hq hgR]
      have hid := GT03.partialV_log (S.solution.2.1 q (hsub hq)) hgR hp0.ne'
      change partialV S.domain (fun z => Real.log (gB z)) q = (gB q)⁻¹*partialV S.domain gB q at hid
      have heq : partialV S.domain gB q = gB q*partialV S.domain (fun z => Real.log (gB z)) q := by
        rw [hid]
        have heq : gB q*(gB q)⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
        rw [← mul_assoc,heq,one_mul]
      rw [heq,abs_mul]
      calc
        _ ≤ (BG*X^(c^2))*(BG/|q.2|) := mul_le_mul hg hlogv (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hw' : eps*Real.log X ≤ 4*Real.log 2 := by simpa only [X,abs_div] using hw
    have hXi := (gamma_log_conversion (eps := eps) (gPos q (hsub hq)) hge0).1
    have hscale : |eps*(2-eps)| ≤ 2*eps := by
      rw [abs_of_nonneg (mul_nonneg he.1.le (by linarith only [he1]))]
      nlinarith only [sq_nonneg eps]
    have hXiB : Real.log (ge q)-Real.log (gB q) ≤ (BC+2*BG)*(1+4*Real.log 2) := by
      rw [hXi]
      calc
        _ ≤ |logarithmicGammaDifference gB ge eps q|+|eps*(2-eps)*Real.log (gB q/2)| := by
          exact (le_abs_self _).trans (abs_sub _ _)
        _ ≤ BC*eps+2*eps*(BG*(1+Real.log X)) := by rw [abs_mul]; gcongr
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left
            (show eps*(1+Real.log X) ≤ 1+4*Real.log 2 by nlinarith only [hw',he1])
            (show 0 ≤ 2*BG by positivity)
          nlinarith only [h,mul_le_mul_of_nonneg_left he1 hBC.le,
            mul_nonneg hBC.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    have hge : |ge q| ≤ B*X^(c^2) := by
      have heq : ge q = gB q*Real.exp (Real.log (ge q)-Real.log (gB q)) := by
        have hgp : 0 < gB q := gPos q (hsub hq)
        rw [Real.exp_sub,Real.exp_log hge0,Real.exp_log hgp]
        field_simp [hgp.ne']
      rw [heq,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hg (Real.exp_le_exp.mpr hXiB) (Real.exp_pos _).le (by positivity)).trans
        ((show BG*X^(c^2)*Real.exp ((BC+2*BG)*(1+4*Real.log 2)) = G*X^(c^2) by dsimp [G]; ring).le.trans
          (mul_le_mul_of_nonneg_right hG' (by positivity)))
    have hre : |S.radiusEps q| ≤ 3*S.radius q := by
      have hsmall := HT |uIn| ⟨abs_nonneg _,hcut.trans hUT'⟩
      rw [Real.rpow_two] at hsmall
      have hqu : |q.1| ≤ |uIn| := by
        rw [abs_of_neg hqU,abs_of_neg hu.2]
        exact neg_le_neg hqR.1
      have h1 : BC*S.radius q*|q.1| ≤ 1 := by
        calc
          _ ≤ BC*|uIn|^2 := by
            rw [pow_two,mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hrU.trans hqu) hqu (abs_nonneg _) (abs_nonneg _)) hBC.le
          _ ≤ 1 := by linarith only [hsmall]
      rw [abs_of_nonneg (hdE.1 q hq).1]
      have hh := (le_abs_self (dr q)).trans hdr
      dsimp [dr,radiusDifference] at hh
      nlinarith only [hh,mul_le_mul_of_nonneg_right h1 hr,
        mul_le_mul_of_nonneg_right he1 (show 0 ≤ BC*S.radius q*|q.1| *S.radius q by positivity),hr]
    have hdgv := (hDiff q hq).2
    have hdg := (hDiff q hq).1
    have hdeq : partialV D (fun z => ge z-gB z) q = partialV D ge q-partialV D g q := by
      rw [partialV_congr (show EqOn (fun z => ge z-gB z) (fun z => ge z-g z) D from
        fun z hz => by change ge z-gB z = ge z-g z; rw [geq hz])]
      · exact partialV_sub (hsE.2.1 q hq) (geReg.differentiableOn (by norm_num) q hq)
          (by
            apply DifferentiableWithinAt.congr
              ((gReg.mono hsub).differentiableOn (by norm_num) q hq)
            · intro z hz
              exact geq hz
            · exact geq hq)
      · exact hq
    change |partialV D (fun z => ge z-gB z) q| ≤ _ at hdgv
    rw [hdeq] at hdgv
    refine ⟨hge,hre,?_⟩
    have hSmall' : |q.1|^2*X^(c^2) ≤ W := by
      have hwU : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu1]
      have hs0 : 0 ≤ 2-c^2*(c^2+1) := by linarith only [hpow,ht.1]
      exact hSmall.trans (by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.rpow_le_one (abs_nonneg _) hwU hs0) hW.le)
    refine rr63Db_actualCommutedSourceBound (hs := hsB) (he := hsE) (hp := hq)
      (s := c^2) (theta := theta) (B := B) (CS := W)
      (hpi q hq) hqV.ne hX (by positivity : 0 ≤ c^2+theta) hr hrU
      (show 0 ≤ eps*theta⁻¹ by positivity) hB hW.le hSmall'
      (fun z hz => ne_of_gt (by linarith only [(hR z hz).2.2.2.2.2.2.1]))
      (fun z hz => ne_of_gt (by linarith only [(hV z hz).1.1]))
      hre (abs_le.mpr ⟨by linarith only [rvL],by linarith only [rvU]⟩)
      (abs_le.mpr ⟨by linarith only [(hV q hq).1.1],by linarith only [(hV q hq).1.2]⟩)
      ?_ hge ?_ ?_ ?_ ?_ ?_ ?_
    · change |g q| ≤ B*X^(c^2)
      rw [geq hq]
      exact hg.trans (mul_le_mul_of_nonneg_right hBg (by positivity))
    · exact hgv.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBg2 (by positivity)) hv.le)
    · change |ge q-g q| ≤ B*(eps*theta⁻¹)*X^(c^2+theta)
      rw [geq hq]
      exact hdg.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hBD' (by nlinarith only [mul_le_mul_of_nonneg_left hti he0.le]) he0.le hB)
        (by positivity))
    · exact hdgv.trans (by
        calc
          BD*eps*|q.2|⁻¹*X^(c^2+theta) = BD*eps*X^(c^2+theta)/|q.2| := by ring
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hBD' (by nlinarith only [mul_le_mul_of_nonneg_left hti he0.le]) he0.le hB)
            (by positivity)) hv.le)
    · exact hdr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hBC' (by nlinarith only [mul_le_mul_of_nonneg_left hti he0.le]) he0.le hB)
          (sq_nonneg _)) (abs_nonneg _))
    · exact hdrv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hBC' (by nlinarith only [mul_le_mul_of_nonneg_left hti he0.le]) he0.le hB)
          (sq_nonneg _)) (by positivity))
    · change |partialV D (partialV D S.radius) q| ≤ B*S.radius q*X*X^(c^2)
      apply hrvv.trans
      change BR*S.radius q*X^(c^2+1) ≤ _
      rw [show c^2+1 = 1+c^2 by ring, Real.rpow_add (zero_lt_one.trans_le hX),Real.rpow_one]
      calc
        _ = BR*(S.radius q*X*X^(c^2)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hBR' (by positivity)).trans_eq (by ring)
  obtain ⟨hg,hr,hq⟩ := hsrc p hp
  exact ⟨hg,hr,(hV p hp).1,hq⟩

/-- Graph nodes RR-63-DB (second D2r) and RR-63-DC2 (D3r).
The complete C estimates and absolute gamma comparison control the source
of the outgoing radius transport on the actual closed incoming segment.
Both possible endpoint values vanish, and the integrating factor is
the positive outgoing radius derivative of the perturbed solution. -/
theorem rr63Db_sourceOutgoingRadiusJets {n : ℕ} {L theta : ℝ}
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
      let dr := radiusDifference S.radius S.radiusEps
      ∀ p ∈ D,
        |partialV D (partialV D dr) p| ≤
          C*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+1+theta) ∧
        |partialU D (partialV D (partialV D dr)) p| ≤
          C*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) := by
  obtain ⟨B,hB,F,hF,US,hUS,hUS1,eS,heS,heS16,heSP,HSrc⟩ :=
    rr63Db_sourceRadiusTransportBound hn hL ht
  obtain ⟨_,_,UR,hUR,_,HR⟩ := rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨W,hW,HS⟩ := rr63Dc2I2_actualSmallWeight hn hL
  let U := min US (min UR UO)
  let J := 6*|L| *B*W
  let C := 1+(12+(1+3*J))*F
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hUS (lt_min hUR hUO.1),eS,heS,?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D dr p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he0 := he.1
  have ht0 := ht.1
  have he16 := he.2.le.trans ((min_le_left _ _).trans heS16)
  have hu1 : -1 ≤ uIn := by
    have hU1 : U ≤ 1/2 := (min_le_left _ _).trans hUS1
    linarith only [hU1,hu.1]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (by linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he0.le he16).2.2.2.1])
  have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
  have hsub : D ⊆ S.domain := by
    rw [hdomB,hDreg]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he0 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heSP))
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have horder := HO c hc uIn (liftU ((min_le_right _ _).trans (min_le_right _ _))) eps
    ⟨he0,lt_min (he.2.trans_le ((min_le_left _ _).trans heS16))
      (he.2.trans_le (min_le_right _ _))⟩
  have hpi : ∀ q ∈ D, q ∈ closure (interior D) := by rw [hDreg]; exact horder.2.2
  have hcenter (t : ℝ) (ht : t ∈ Icc uIn (uEps eps)) : (t,t) ∈ D :=
    hDreg.symm ▸ (show (t,t) ∈ regionIEps uIn (uEps eps) c L eps from
      ⟨ht.1,ht.2,le_rfl,(horder.2.1 t ht).le⟩)
  have hdiag (t : ℝ) (ht : (t,t) ∈ D) :
      UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t :=
    (uniqueDiffOn_Icc horder.1 t ⟨(hdomE ▸ ht : (t,t) ∈ regionIEps uIn
      (uEps eps) c L eps).1,(hdomE ▸ ht : (t,t) ∈ regionIEps uIn (uEps eps) c L eps).2.1⟩).mono
        (fun z hz => hcenter z hz)
  have hz := rr63Db_secondRadiusBoundary S hsub hdB hdE horder.1
    (horder.2.1 _ ⟨horder.1.le,le_rfl⟩) hcenter hdiag (fun t ht => hpi _ (hcenter t ht))
  have hR := HR U eS ((min_le_right _ _).trans (min_le_left _ _)) heS16 heSP
    c hc uIn hu eps he S hdomB hdomE hdB
  have hsrc := HSrc c hc uIn (liftU (min_le_left _ _)) eps he S hdomB hdomE hdB hdE
  let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  let b := min p.2 (uEps eps)
  have hb : p.1 ≤ b := le_min hpR.2.2.1 hpR.2.1
  have htri := rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hpR
  have hseg (s : ℝ) (hs : s ∈ Icc p.1 b) : (s,p.2) ∈ D :=
    hDreg.symm ▸ (htri ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),le_rfl⟩)
  have hzero : partialV D (partialV D dr) (b,p.2) = 0 := by
    by_cases hp' : p.2 ≤ uEps eps
    · rw [show b = p.2 from min_eq_left hp']
      exact hz.1 p.2 ⟨hpR.1.trans hpR.2.2.1,hp'⟩
    · have hb' : b = uEps eps := min_eq_right (le_of_not_ge hp')
      have heR : (b,p.2) ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hseg b ⟨hb,le_rfl⟩
      rw [hb']
      exact hz.2 p.2 ⟨le_of_not_ge hp',by simpa only [hb'] using heR.2.2.2⟩
  have hpV : p.2 < 0 := hpR.2.2.2.trans_lt
    (vCurveEps_neg c L eps p.1 hL hce (hpR.2.1.trans_lt (uEps_neg he0)))
  have hpB : p ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hsub hp
  have hbS := S.solution
  have hbD := hdB
  rw [hdomB] at hbS hbD
  have hRad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps)
    (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)) hL.le
    (LocRi191.gtContU_solution_two hbS) hbD p hpB
  have hgap : b-p.1 ≤ 4*S.radius p := by linarith only [min_le_left p.2 (uEps eps),hRad.2.1]
  let M := F*(eps*theta⁻¹)*|p.1/p.2|^(c^2+1+theta)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsource (s : ℝ) (hs : s ∈ Icc p.1 b) := (hsrc (s,p.2) (hseg s hs)).2.2.2
  have hsegBound (s : ℝ) (hs : s ∈ Icc p.1 b) :
      |partialU D (partialV D (partialV D dr)) (s,p.2) -
        (L/2)*ge (s,p.2)*S.radiusEps (s,p.2)*partialV D (partialV D dr) (s,p.2)| ≤ M := by
    apply (hsource s hs).trans
    exact mul_le_mul_of_nonneg_left
      (by
        simpa only [Prod.fst,Prod.snd,abs_div] using
          (rr63Dc2I2_weightMonotone (a := 0) (b := c^2+1+theta) hpV (by norm_num)
            (by positivity) (show (s,p.2) ∈ deltaTriangle (uEps eps) p from
              ⟨hs.1,hs.2.trans (min_le_right _ _),hs.2.trans (min_le_left _ _),le_rfl⟩)).2)
      (by positivity)
  have hk : |(L/2)*ge p*S.radiusEps p| *(b-p.1) ≤ J := by
    obtain ⟨hg,hr,_⟩ := hsrc p hp
    have hRU := (hR p hp).2.2.2.2.2.1
    have hW' := HS c eps uIn hc he.1 he16 hu1 p hpR (S.radius p) hRad.1 hRU
    have huIn1 : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu1]
    have hW'' : (S.radius p)^2*|p.1/p.2|^(c^2) ≤ W := by
      exact hW'.trans (by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.rpow_le_one (abs_nonneg _) huIn1 (by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)])) hW.le)
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ |L|/2*(B*|p.1/p.2|^(c^2))*(3*S.radius p)*(4*S.radius p) := by
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hr (abs_nonneg _) (by positivity))
          hgap (sub_nonneg.mpr hb) (by have := hRad.1; positivity)
      _ = 6*|L| *B*((S.radius p)^2*|p.1/p.2|^(c^2)) := by ring
      _ ≤ J := mul_le_mul_of_nonneg_left hW'' (by positivity)
  have h := rr63Db_radiusDifferenceSecondThirdOnSegment hsB hsE hb hM hseg
    (fun s hs => (hsrc (s,p.2) (hseg s hs)).2.2.1) hzero hgap hsegBound hk
  have hC1 : 12*F ≤ C := by
    dsimp only [C]
    nlinarith only [mul_nonneg (show 0 ≤ 1+3*J by positivity) hF]
  have hC2 : (1+3*J)*F ≤ C := by dsimp only [C]; nlinarith only [hF]
  obtain ⟨u,v⟩ := p
  refine ⟨h.1.trans ?_,h.2.trans ?_⟩
  · calc
      _ = (12*F)*eps*theta⁻¹*S.radius (u,v)*|(u,v).1/(u,v).2|^(c^2+1+theta) := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 he0.le)
          (inv_nonneg.mpr ht0.le)) hRad.1) (by positivity)
  · calc
      _ = ((1+3*J)*F)*eps*theta⁻¹*|(u,v).1/(u,v).2|^(c^2+1+theta) := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC2 he0.le) (inv_nonneg.mpr ht0.le)) (by positivity)

end CriticalCollapse.Prio7
