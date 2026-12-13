module

public import CriticalCollapse.Proofs.Prio7.SourceGammaSharp
public import CriticalCollapse.Proofs.Prio7.SourceOutgoingChart

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainB

/-- Graph node RR-63-DC2 (RR-63D-C2 §3.1–3.4).
The actual outgoing gamma and its first derivative have uniform
majorants on the full epsilon domain. The logarithmic comparison
controls the undifferentiated factor without a loss of exponent. -/
theorem rr63Dc2_sourceOutgoingGammaBounds {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ uRR > 0, uRR ≤ 1 ∧ ∃ epsRR > 0,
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
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      ∀ p ∈ D,
        |ge p| ≤ C*|p.1/p.2|^(c^2) ∧
        |partialV D ge p| ≤ C/|p.2| *|p.1/p.2|^(c^2+theta) := by
  obtain ⟨BC,hBC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨BG,hBG,UG,hUG,hUG1,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨BD,hBD,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceGammaSharp hn hL ht
  obtain ⟨UV,hUV,eV,heV,_,HV⟩ := rr63B_sourceOutgoingChart hn hL
  obtain ⟨eW,heW,heW16,HW⟩ := RrChainA.rrP_regionWidths hn hL
  let U := min UG (min UC (min UD UV))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eC (min eD (min eV (min eW eP)))
  let G := Real.exp ((BC+2*BG)*(1+4*Real.log 2))*BG
  let C := G+BG^2+BD
  have hBG0 : 0 < BG := zero_lt_one.trans_le hBG
  have hG : 0 < G := by dsimp [G]; positivity
  have hUC' : U ≤ UC := (min_le_right _ _).trans (min_le_left _ _)
  have hUG' : U ≤ UG := min_le_left _ _
  have hUD' : U ≤ UD := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUV' : U ≤ UV := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have heC' : e ≤ eC := min_le_left _ _
  have heD' : e ≤ eD := (min_le_right _ _).trans (min_le_left _ _)
  have heV' : e ≤ eV := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heW' : e ≤ eW := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have heP' : e ≤ eP := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hUG (lt_min hUC (lt_min hUD hUV)),
    hUG'.trans hUG1,e,lt_min heC (lt_min heD (lt_min heV (lt_min heW (by dsimp [eP]; positivity)))),
    heW'.trans heW16,heP',?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D ge q hq
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hu1 : -1 ≤ uIn := by linarith only [neg_abs_le uIn,hcut.trans (hUG'.trans hUG1)]
  have he16' : e ≤ 1/16 := heW'.trans heW16
  have he16 : eps ≤ 1/16 := (liftE he16').2.le.trans (min_le_left _ _)
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have he0 := he.1
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (by linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have heP0 := (liftE heP').2.le.trans (min_le_left _ _)
  have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
  have hsub : D ⊆ S.domain := by
    rw [hdomB,hDreg]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 heP0
  have hsE := S.solutionEps
  have hV := HV c hc uIn (liftU hUV') eps (liftE heV') S hdomB hdomE hdB hdE
  have hC := HC c hc uIn (liftU hUC') eps (liftE heC') S hdomB hdomE hdB hdE
  have hDiff := HD c hc uIn (liftU hUD') eps (liftE heD') S hdomB hdomE hdB hdE
  obtain ⟨gReg,gPos,gBounds⟩ := HG c uIn hc hu.2 (hcut.trans hUG') S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at gReg gPos gBounds
  let gB := fun q => S.OmegaSq q/partialV S.domain S.radius q
  have geReg : ContDiffOn ℝ 3 ge D := by
    apply hsE.2.2.1.div (contDiffOn_partialV (n := 3) hsE.2.2.2.1 hsE.2.1)
    intro q hq
    exact ne_of_gt (by linarith only [(hV q hq).1.1])
  let X := |q.1/q.2|
  have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
  obtain ⟨hqU,hqV,_,_,hq1,_,_,hw⟩ := HW c eps uIn hc he.1
    ((liftE heW').2.le.trans (min_le_left _ _)) hu1 q hqR
  have hv := abs_pos.mpr hqV.ne
  have hX : 1 ≤ X := by
    dsimp [X]
    rw [abs_div,le_div_iff₀ hv,one_mul,abs_of_neg hqU,abs_of_neg hqV]
    exact neg_le_neg hqR.2.2.1
  obtain ⟨hg,hlog,hlogv⟩ := gBounds q (hsub hq)
  have hEll := (hC q hq).2.1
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
  have hgv : |partialV D gB q| ≤ BG^2*X^(c^2)/|q.2| := by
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
  have hge : |ge q| ≤ G*X^(c^2) := by
    have heq : ge q = gB q*Real.exp (Real.log (ge q)-Real.log (gB q)) := by
      have hgp : 0 < gB q := gPos q (hsub hq)
      rw [Real.exp_sub,Real.exp_log hge0,Real.exp_log hgp]
      field_simp [hgp.ne']
    rw [heq,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hg (Real.exp_le_exp.mpr hXiB) (Real.exp_pos _).le (by positivity)).trans
      (show BG*X^(c^2)*Real.exp ((BC+2*BG)*(1+4*Real.log 2)) = G*X^(c^2) by dsimp [G]; ring).le

  have hdiff := (hDiff q hq).2
  rw [partialV_sub (hsE.2.1 q hq) (geReg.differentiableOn (by norm_num) q hq)
    ((gReg.mono hsub).differentiableOn (by norm_num) q hq)] at hdiff
  have hXpow : X^(c^2) ≤ X^(c^2+theta) :=
    Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right ht.1.le)
  refine ⟨hge.trans (by gcongr; dsimp only [C]; linarith only [sq_nonneg BG,hBD]),
    ?_⟩
  have heq : partialV D ge q = partialV D gB q+(partialV D ge q-partialV D gB q) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add hgv hdiff |>.trans ?_)
  change BG^2*X^(c^2)/|q.2|+BD*eps*|q.2|⁻¹*X^(c^2+theta) ≤ C/|q.2| *X^(c^2+theta)
  calc
    _ ≤ BG^2*X^(c^2+theta)/|q.2|+BD*1*|q.2|⁻¹*X^(c^2+theta) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXpow (sq_nonneg BG)) hv.le)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he1 hBD.le) (inv_nonneg.mpr hv.le)) (by positivity))
    _ = (BG^2+BD)/|q.2| *X^(c^2+theta) := by ring
    _ ≤ _ := by gcongr; dsimp only [C]; linarith only [hG]

end CriticalCollapse.Prio7
