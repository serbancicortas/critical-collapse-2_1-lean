module

public import CriticalCollapse.Proofs.RiEps.BondiGammaLowRadial
public import CriticalCollapse.Proofs.RiEps.ThirdRadiusWeightedSegment
public import CriticalCollapse.Proofs.RiEps.BondiConeJets
public import CriticalCollapse.Proofs.Ria279.UniformEstimatesSeven

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem RrChainB Rrx294

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): the third outgoing radius
weight above the characteristic on the prescribed solution, including
the characteristic endpoint. The proof uses the original radius data
and transports the normalized jet with the two lower gamma weights. -/
theorem rieBC3_thirdRadius_aboveCEps_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U0 > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U0) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D, uEps eps ≤ p.2 →
        |partialV D (partialV D (partialV D S.radiusEps)) p| ≤ C/|p.2|^2 := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rieBC3_gammaLowRadial_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨_,_,R,hR,UR,hUR,hUR1,HR⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  let U0 := min UB (min UM (min UJ (min UO UR)))
  let e := min eB eM
  let A := M*W+4*M+B+B*(1+M*W)
  let J := R*W
  let C := 4*J+|L/2| *(3*A+11*A^2)*(9*W)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA1 : M*W ≤ A := by dsimp [A]; linarith only [hM,hB,show 0 ≤ B*(1+M*W) by positivity]
  have hA2 : 4*M ≤ A := by dsimp [A]; linarith only [hB,show 0 ≤ M*W by positivity,show 0 ≤ B*(1+M*W) by positivity]
  have hA3 : B ≤ A := by dsimp [A]; linarith only [hM,show 0 ≤ M*W by positivity,show 0 ≤ B*(1+M*W) by positivity]
  have hA4 : B*(1+M*W) ≤ A := by dsimp [A]; linarith only [hM,hB,show 0 ≤ M*W by positivity]
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heB.2
  refine ⟨C,by dsimp [C,J]; positivity,U0,lt_min hUB (lt_min hUM (lt_min hUJ.1 (lt_min hUO.1 hUR))),
    e,⟨lt_min heB.1 heM,he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D p hp hpabove
  have liftU {Z : ℝ} (h : U0 ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hcutR : |uIn| ≤ UR := by
    have h : U0 ≤ UR := by simp [U0,min_le_iff]
    rw [abs_of_neg hu.2]
    linarith only [hu.1,h]
  have hcut : |uIn| ≤ 1 := hcutR.trans hUR1
  have hu1 : -1 ≤ uIn := by rw [abs_of_neg hu.2] at hcut; linarith only [hcut]
  have hen : eps ≤ 1/16 := (liftE he16').2.le.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [hen])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  let b := uEps eps
  have hb0 : b < 0 := uEps_neg he.1
  have huP := hpR.2.1.trans_lt hb0
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  let U := |p.1|
  let V := |p.2|
  let X := |p.1/p.2|
  let w := X^(c^2)
  have hU : 0 < U := abs_pos.mpr huP.ne
  have hV : 0 < V := abs_pos.mpr hvP.ne
  have hVU : V ≤ U := by dsimp [U,V]; rw [abs_of_neg huP,abs_of_neg hvP]; exact neg_le_neg hpR.2.2.1
  have hw : 0 ≤ w := by dsimp [w,X]; positivity
  have hz : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hgain : U^2*w ≤ W := (HW c eps uIn (c^2) hc le_rfl hc1.le
    he.1 hen hu1 p hpR U hU.le le_rfl).trans
      (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hz))
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 b) : (t,p.2) ∈ D := by
    change (t,p.2) ∈ S.domainEps
    rw [hDE]
    have ht0 := ht.2.trans_lt hb0
    have hh : |t| ≤ |p.1| := by rw [abs_of_neg ht0,abs_of_neg huP]; exact neg_le_neg ht.1
    have hpow : 0 ≤ 1 + alphaEps c eps/(cEps c eps)^2 := by unfold alphaEps; positivity
    have hcoef : 0 ≤ curveCoeffEps c L eps := (RrChainA.rrP_curveCoefficient_pos hL).le
    have hcurve : vCurveEps c L eps p.1 ≤ vCurveEps c L eps t := by
      unfold vCurveEps
      have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) hh hpow) hcoef
      unfold curveCoeffEps at h
      linarith only [h]
    exact ⟨hpR.1.trans ht.1,ht.2,ht.2.trans hpabove,hpR.2.2.2.trans hcurve⟩
  have hterminal := hseg b ⟨hpR.2.1,le_rfl⟩
  have hterminalR : (b,p.2) ∈ regionIEps uIn b c L eps := hDE ▸ hterminal
  have hcone : p.2 ∈ Icc b (vCurveEps c L eps b) := ⟨hpabove,hterminalR.2.2.2⟩
  have hbIn : (b,p.2) ∈ S.domain := S.cone p.2 hcone
  have hBG := HR c (curveCoeffEps c L 0/4) uIn (rr63Dc2I2_backgroundParameter (Λ := L) hn hc)
    hu.2 hcutR S.OmegaSq S.radius S.phi
    (hDB ▸ LocRi191.gtContU_solution_two S.solution) (hDB ▸ hdB)
  rw [← hDB] at hBG
  have hB3 := (hBG.2.2.2.1 (b,p.2) hbIn).2.2.2.2.2.2.1
  have hTrace := (rieBC3_outgoing_jets_onCEps S p.2 hcone 3 (by decide)).2
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hTrace
  have hcPow (t : ℝ) (ht : t ∈ Icc p.1 b) : |t/p.2|^(c^2) ≤ w := by
    have ht0 := ht.2.trans_lt hb0
    have ha : |t| ≤ U := by dsimp [U]; rw [abs_of_neg ht0,abs_of_neg huP]; exact neg_le_neg ht.1
    apply Real.rpow_le_rpow (abs_nonneg _) _ (sq_nonneg c)
    dsimp [X]
    rw [abs_div,abs_div]
    exact div_le_div_of_nonneg_right ha hV.le
  have hEnd : |partialV D (partialV D (partialV D S.radiusEps)) (b,p.2)| ≤ J/V^2 := by
    change _ ≤ R*|b|^(c^2+2)*V^(-c^2-2) at hB3
    rw [hTrace]
    have hfactor : |b|^(c^2+2)*V^(-c^2-2) = |b|^2*|b/p.2|^(c^2)/V^2 := by
      rw [abs_div,Real.div_rpow (abs_nonneg b) hV.le]
      change |b|^(c^2+2)*V^(-c^2-2) = |b|^2*(|b|^(c^2)/V^(c^2))/V^2
      rw [Real.rpow_add (abs_pos.mpr hb0.ne),Real.rpow_two,
        show -c^2-2 = -(c^2+2) by ring,Real.rpow_neg hV.le,Real.rpow_add hV,Real.rpow_two]
      ring
    have hbU : |b| ≤ U := by dsimp [U]; rw [abs_of_neg hb0,abs_of_neg huP]; exact neg_le_neg hpR.2.1
    calc
      _ ≤ R*(|b|^2*|b/p.2|^(c^2)/V^2) := hB3.trans_eq (by rw [← hfactor]; ring)
      _ ≤ R*(U^2*w/V^2) := by gcongr; exact hcPow b ⟨hpR.2.1,le_rfl⟩
      _ ≤ R*(W/V^2) := by gcongr
      _ = _ := by dsimp [J]; ring
  let r := S.radiusEps
  let P := partialV D r
  let K := partialV D P
  let G := fun q => S.OmegaEpsSq q/P q
  let chart := Gt36.bondiMap r
  let BI := chart '' D
  let GB := fun q => G (Function.invFunOn chart D q)
  have hM := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (min_le_right _ _)) S hDB hDE hdB hdE
  have hB := HB c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hJ := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hO := (HO c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16')).2.2
  have hClosure : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact hO
  have hPos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < P q :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hM q hq).2.2.1.1
  have hgMem : G ∈ ({S.phiEps,G,fun q => -2*partialU D r q} : Set (ℝ × ℝ → ℝ)) := by simp
  have hjG := (hJ.2.2.1 G hgMem).2
  have htop : b-p.1 ≤ 3*U := by dsimp [U]; rw [abs_of_neg huP]; linarith only [hb0,huP]
  have hVU3 : V ≤ 3*U := by linarith only [hU,hVU]
  have ht4 : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  have ha' := (Prio7.rr63Dc2_subcriticalSourceMargin hn hc ht4).1
  let j := c^2+theta
  have hdelta : 0 ≤ 2-j*(j+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha'.le) (show 0 ≤ j+2 by dsimp [j]; positivity [ht.1])]
  have H := rieBC3_thirdRadius_bound_onSegment S.solutionEps hClosure hPos
    hpR.2.1 hseg (U := 3*U) (V := V) (w := w) hV hVU3 htop hA hw hEnd
  have Hann := H (by
    intro t ht'
    let q := (t,p.2)
    let Q := |t/p.2|
    have hq := hseg t ht'
    have hqR : q ∈ regionIEps uIn b c L eps := hDE ▸ hq
    have ht0 := ht'.2.trans_lt hb0
    have hT : 0 < |t| := abs_pos.mpr ht0.ne
    have hTU : |t| ≤ U := by dsimp [U]; rw [abs_of_neg ht0,abs_of_neg huP]; exact neg_le_neg ht'.1
    obtain ⟨_,hr, hp',_,hΩ,_,_,_,_,hk,hrB⟩ := hM q hq
    have hps := hPos q hq
    have hp1 := hp'.2.trans (by norm_num : (3:ℝ)/4 ≤ 1)
    have hInv : (P q)⁻¹ ≤ 4 := by
      have h := (inv_le_inv₀ hps (by norm_num : (0:ℝ) < 1/4)).2 hp'.1
      norm_num at h
      exact h
    have hQ : 0 < Q := by dsimp [Q]; rw [abs_div]; positivity
    have hGainT : |t|^2*Q^j ≤ W := (HW c eps uIn j hc (le_add_of_nonneg_right ht.1.le)
      ha'.le he.1 hen hu1 q hqR |t| hT.le le_rfl).trans
        (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hdelta))
    have hr0 : 0 ≤ S.radius q := by
      have h1 := (hdE.1 q hq).1
      linarith only [h1,hr]
    have hK' : |K q| ≤ M*W/V := by
      change |K q| ≤ M*S.radius q*Q^(c^2+1+theta) at hk
      have hGainR : S.radius q*|t| *Q^j ≤ W := by
        refine le_trans ?_ hGainT
        rw [pow_two]
        gcongr
      have hvq : Q*V = |t| := by dsimp [Q,V]; rw [abs_div,div_mul_cancel₀ _ hV.ne']
      rw [show c^2+1+theta = j+1 by dsimp [j]; ring,Real.rpow_add hQ,Real.rpow_one] at hk
      calc
        _ ≤ M*S.radius q*(Q^j*Q) := hk
        _ = M*(S.radius q*|t| *Q^j)/V := by rw [← hvq]; field_simp
        _ ≤ _ := by gcongr
    have hG0 : |G q| ≤ (4*M)*w := by
      show |S.OmegaEpsSq q/P q| ≤ _
      rw [abs_div,abs_of_pos hps,div_eq_mul_inv]
      calc
        _ ≤ (M*Q^(c^2))*4 := by
          exact mul_le_mul hΩ hInv (inv_nonneg.mpr hps.le) (by positivity)
        _ ≤ (M*w)*4 := by gcongr; exact hcPow t ht'
        _ = _ := by ring
    have hb := hB q hq
    have e1 : partialV BI GB (chart q) = partialV D G q/P q := (hjG q hq).2.1
    have e2 : partialV BI (partialV BI GB) (chart q) =
        partialV D (partialV D G) q/P q^2 - K q*partialV D G q/P q^3 := (hjG q hq).2.2.1
    have e1' : partialV D G q = P q*partialV BI GB (chart q) := by
      rw [e1]
      field_simp [hps.ne']
    have e2' : partialV D (partialV D G) q =
        (P q)^2*partialV BI (partialV BI GB) (chart q)+K q*partialV BI GB (chart q) := by
      rw [e2,e1]
      field_simp [hps.ne']
      <;> ring
    have b1 : |partialV BI GB (chart q)| ≤ B*w/V := hb.1.trans (by gcongr; exact hcPow t ht')
    have b2 : |partialV BI (partialV BI GB) (chart q)| ≤ B*w/V^2 :=
      hb.2.1.trans (by gcongr; exact hcPow t ht')
    have g1 : |partialV D G q| ≤ B*w/V := by
      rw [e1',abs_mul,abs_of_pos hps]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans b1
    have g2 : |partialV D (partialV D G) q| ≤ B*(1+M*W)*w/V^2 := by
      rw [e2']
      calc
        _ ≤ |(P q)^2*partialV BI (partialV BI GB) (chart q)|+
             |K q*partialV BI GB (chart q)| := abs_add_le _ _
        _ ≤ 1^2*(B*w/V^2)+(M*W/V)*(B*w/V) := by
          rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
          gcongr
        _ = _ := by ring
    have hru : r q ≤ 3*U := hr.trans (mul_le_mul_of_nonneg_left (hrB.trans hTU) (by norm_num))
    exact ⟨(hdE.1 q hq).1,hru,hp',hK'.trans (by gcongr),hG0.trans (by gcongr),
      g1.trans (by gcongr),g2.trans (by gcongr)⟩)
  have hgain3 : (3*U)^2*w ≤ 9*W := by
    calc
      _ = 9*(U^2*w) := by ring
      _ ≤ _ := by gcongr
  rw [Prod.mk.eta] at Hann
  exact Hann.trans (by dsimp only [C]; gcongr)

end CriticalCollapse.RiEps
