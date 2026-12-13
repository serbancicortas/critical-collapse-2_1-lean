module

public import CriticalCollapse.Proofs.RrChainB.DBSourceLogJet

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211 Rrx294

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, G01 intermediates):
the uniform exponential cap, logarithmically sharp exponential
remainder and outgoing log-gamma difference on the source developments. -/
theorem rieDU_outgoingLogGamma_onSource {n : ℕ} {L theta : ℝ}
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
      let Xi := fun q => Real.log (ge q)-Real.log (g q)
      ∀ p ∈ D,
        Real.exp (Xi p) ≤ C ∧
        |Real.exp (Xi p)-1| ≤ C*eps*(1+Real.log |p.1/p.2|) ∧
        |partialV D Xi p| ≤ C*eps/|p.2| := by
  obtain ⟨BC,hBC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨BD,hBD,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceLogJet hn hL ht
  obtain ⟨B,hB,UB,hUB,hUB1,HB⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨eW,heW,heW16,HW⟩ := RrChainA.rrP_regionWidths hn hL
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let U := min UC (min UD UB)
  let e := min eC (min eD (min eW eP))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let A := BC+2*B
  let M := A*(1+4*Real.log 2)
  let C := Real.exp M+Real.exp M*A+BD+2*B
  have hB0 := zero_le_one.trans hB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,U,lt_min hUC (lt_min hUD hUB),
    e,lt_min heC (lt_min heD (lt_min heW (by dsimp [eP]; positivity))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D g ge Xi p hp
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
  have hlogX : 0 ≤ Real.log |p.1/p.2| := Real.log_nonneg hX
  have hXiId : Xi p = logarithmicGammaDifference g ge eps p-
      eps*(2-eps)*Real.log (g p/2) := by
    dsimp [Xi,logarithmicGammaDifference]
    rw [Real.log_div (hgpos p (hsub hp)).ne' (by norm_num : (2:ℝ) ≠ 0)]
    ring
  have he0 := he.1.le
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hscale : |eps*(2-eps)| ≤ 2*eps := by
    rw [abs_of_nonneg (mul_nonneg he0 (by linarith only [he1]))]
    nlinarith only [sq_nonneg eps]
  have hXi : |Xi p| ≤ A*eps*(1+Real.log |p.1/p.2|) := by
    rw [hXiId]
    calc
      _ ≤ |logarithmicGammaDifference g ge eps p|+
          |eps*(2-eps)*Real.log (g p/2)| := abs_sub _ _
      _ ≤ BC*eps+(2*eps)*(B*(1+Real.log |p.1/p.2|)) := by rw [abs_mul]; gcongr
      _ ≤ _ := by dsimp [A]; nlinarith only [mul_nonneg (mul_nonneg hBC.le he0) hlogX]
  have hXiM : |Xi p| ≤ M := hXi.trans (by
    dsimp [M]
    have hw : eps*(1+Real.log |p.1/p.2|) ≤ 1+4*Real.log 2 := by
      nlinarith only [hWidth,he1]
    nlinarith only [mul_le_mul_of_nonneg_left hw hA])
  have hExp : Real.exp (Xi p) ≤ Real.exp M :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hXiM)
  have hDiff : |Real.exp (Xi p)-1| ≤ (Real.exp M*A)*eps*(1+Real.log |p.1/p.2|) := by
    calc
      _ ≤ Real.exp M*|Xi p| := exp_sub_one_le_of_abs_le hXiM
      _ ≤ Real.exp M*(A*eps*(1+Real.log |p.1/p.2|)) := by gcongr
      _ = _ := by ring
  have eXi := (rr63Dc2E2_relativeLogJets (eps := eps) S.solutionEps.2.1
    ((hg.mono hsub).of_le (by norm_num)) (hge.of_le (by norm_num))
    (fun q hq => hgpos q (hsub hq)) hgepos hp).1
  have hXiv : |partialV D Xi p| ≤ (BD+2*B)*eps/|p.2| := by
    change partialV D Xi p = _ at eXi
    rw [eXi]
    calc
      _ ≤ |partialV D (logarithmicGammaDifference g ge eps) p|+
          |eps*(2-eps)*partialV D (fun q => Real.log (g q)) p| := abs_sub _ _
      _ ≤ BD*eps/|p.2|+(2*eps)*(B/|p.2|) := by rw [abs_mul]; gcongr
      _ = _ := by ring
  have hEA : 0 ≤ Real.exp M*A := by positivity
  have hCE : Real.exp M ≤ C := by dsimp [C]; linarith only [hEA,hBD,hB0]
  have hCA : Real.exp M*A ≤ C := by dsimp [C]; linarith only [Real.exp_pos M,hBD,hB0]
  have hCV : BD+2*B ≤ C := by dsimp [C]; linarith only [Real.exp_pos M,hEA]
  have hlog1 : 0 ≤ 1+Real.log |p.1/p.2| := by linarith only [hlogX]
  exact ⟨hExp.trans hCE,hDiff.trans (by gcongr),hXiv.trans (by gcongr)⟩

end CriticalCollapse.RiEps
