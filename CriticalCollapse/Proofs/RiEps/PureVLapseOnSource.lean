module

public import CriticalCollapse.Proofs.RiEps.PureVLapseSignedBounds
public import CriticalCollapse.Proofs.RiEps.PrescribedBackgroundRestriction

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData Ri211 Elem RrChainA GammaCe Rrx294 GarfExact Rij276

/-- RIE-HU, pure outgoing completion: add the explicit Garfinkle
log-lapse jets to the three actual lapse-error jets on the same closed carrier. -/
theorem pureVLogLapse_of_error {D : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ}
    {L c C : ℝ} (hs : IsDoubleNullSolution 3 L D O r f) (hsub : D ⊆ D0)
    (hc : |c| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ D) :
    let E := logLapseError O c
    let V := |p.2|
    |partialV D E p| ≤ C/V →
    |partialV D (partialV D E) p| ≤ C/V^2 →
    |partialV D (partialV D (partialV D E)) p| ≤ C/V^3 →
    let l := fun q => Real.log (O q)
    |partialV D l p| ≤ (C+2)/V ∧
    |partialV D (partialV D l) p| ≤ (C+2)/V^2 ∧
    |partialV D (partialV D (partialV D l)) p| ≤ (C+2)/V^3 := by
  intro E V h1 h2 h3 l
  let g := fun q => Real.log (lapse c q)
  have hV : 0 < V := abs_pos.mpr (hsub hp).2.ne
  have hl : ContDiffOn ℝ 3 l D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hg : ContDiffOn ℝ 3 g D0 := by
    have h := garfExact_solution c 3 (by norm_num)
    exact h.2.2.1.log (fun q hq => (h.2.2.2.2.2.1 q hq).ne')
  have hg1 := contDiffOn_partialV (n := 2) hg garfExact_uniqueDiff
  have hg2 := contDiffOn_partialV (n := 1) hg1 garfExact_uniqueDiff
  have e1 : EqOn (partialV D g) (partialV D0 g) D := fun q hq =>
    Model2.partialV_subset hsub hs.2.1 hq (hg.differentiableOn (by norm_num) q (hsub hq))
  have e2 : EqOn (partialV D (partialV D g)) (partialV D0 (partialV D0 g)) D := by
    intro q hq
    rw [partialV_congr e1 hq]
    exact Model2.partialV_subset hsub hs.2.1 hq (hg1.differentiableOn (by norm_num) q (hsub hq))
  have e3 : partialV D (partialV D (partialV D g)) p = partialV D0 (partialV D0 (partialV D0 g)) p := by
    rw [partialV_congr e2 hp]
    exact Model2.partialV_subset hsub hs.2.1 hp (hg2.differentiableOn (by norm_num) p (hsub hp))
  have ⟨_,_,_,_,_,_,hgV,hgVV⟩ := GarfEight.garfEight_sourceBounds c hc (hsub hp)
  have hgVVV := GarfEight.garfEight_lapseThird c (hsub hp)
  have hc2 : c^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  rw [show E = fun q => l q-g q from rfl,
    partialV_sub (hs.2.1 p hp) (hl.differentiableOn (by norm_num) p hp)
      ((hg.mono hsub).differentiableOn (by norm_num) p hp),e1 hp] at h1
  rw [show E = fun q => l q-g q from rfl,
    Ria279.ribLapse2_second_sub hs.2.1 (hl.of_le (by norm_num)) ((hg.mono hsub).of_le (by norm_num)) hp,
    e2 hp] at h2
  rw [show E = fun q => l q-g q from rfl,
    Ria279.ribC3lapse_third_sub hs.2.1 hl (hg.mono hsub) hp,e3] at h3
  have addBack {a b W : ℝ} (ha : |a-b| ≤ C/W) (hb : |b| ≤ 2/W) :
      |a| ≤ (C+2)/W := by
    calc
      _ ≤ |a-b|+|b| := by simpa only [sub_add_cancel] using abs_add_le (a-b) b
      _ ≤ C/W+2/W := add_le_add ha hb
      _ = _ := by ring
  have hgv' : |partialV D0 g p| ≤ 2/V := by
    apply hgV.trans
    change V^(-1:ℝ) ≤ _
    rw [Real.rpow_neg_one,← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hgvv' : |partialV D0 (partialV D0 g) p| ≤ 2/V^2 := by
    apply hgVV.trans
    change V^(-2:ℝ) ≤ _
    rw [Real.rpow_neg hV.le,Real.rpow_two,← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hgvvv' : |partialV D0 (partialV D0 (partialV D0 g)) p| ≤ 2/V^3 := by
    apply hgVVV.trans
    change 2*c^2*V^(-3:ℝ) ≤ _
    rw [Real.rpow_neg hV.le,Real.rpow_ofNat,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith only [hc2]) (by positivity)
  exact ⟨addBack h1 hgv',addBack h2 hgvv',addBack h3 hgvvv'⟩

/-- RIE-HU, pure outgoing completion: the actual prescribed solution
has all three coarse outgoing log-lapse bounds on its closed Region I.
The epsilon cutoff includes the registered A3 cutoff. -/
theorem pureVLogLapse_onSource {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ U ∈ Ioc (0:ℝ) (1/2), ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let l := fun q => Real.log (S.OmegaEpsSq q)
      ∀ p ∈ D,
        |partialV D l p| ≤ C/|p.2| ∧
        |partialV D (partialV D l) p| ≤ C/|p.2|^2 ∧
        |partialV D (partialV D (partialV D l)) p| ≤ C/|p.2|^3 := by
  obtain ⟨C,hC,U,hU,e,he,H⟩ := pureVLapseError_onCanonicalRegion hn hL
  refine ⟨C+2,by positivity,min U (1/2),⟨lt_min hU.1 (by norm_num),min_le_right _ _⟩,
    min e (1/16),⟨lt_min he (by norm_num),min_le_right _ _⟩,?_⟩
  intro c hc uIn hu eps hE S hSB hSE hdB hdE D l p hp
  have hU' : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1,min_le_left U (1/2)]
  have hu1 : -1 < uIn := by linarith only [hu.1,min_le_right U (1/2)]
  have heE : eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)) :=
    ⟨hE.1,lt_min (hE.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hE.2.trans_le (min_le_right _ _))⟩
  have ha := (bn01_between_iff hu.2 hu1 hE.1).2 (hE.2.trans_le (min_le_right _ _))
  obtain ⟨T,hTB,hTE,htB,htE,HT⟩ := H c hc uIn hu.2 hU' eps heE
  have hK := rrP_curveCoefficient_pos (c := c) (eps := 0) hL
  have hfields := prescribedRegionI_eq_of_backgroundRestriction hL (div_pos hK (by norm_num)) hK
    ha.2 ha.1.le T.hab S T hSB hTB hSE hTE hdB htB hdE (hTE.symm ▸ htE)
  let G := regionIEps uIn (uEps eps) c L eps
  let ET := logLapseError T.OmegaEpsSq (cEps c eps)
  let ES := logLapseError S.OmegaEpsSq (cEps c eps)
  have hEq : EqOn ES ET G := by
    intro q hq
    simp only [ES,ET,logLapseError,(hfields q hq).1]
  have hEq1 : EqOn (partialV G ES) (partialV G ET) G := fun q hq => partialV_congr hEq hq
  have hEq2 : EqOn (partialV G (partialV G ES)) (partialV G (partialV G ET)) G :=
    fun q hq => partialV_congr hEq1 hq
  have hpG : p ∈ G := by simpa only [G,← hSE] using hp
  obtain ⟨h1,h2,h3⟩ := HT p hpG
  rw [← hEq1 hpG] at h1
  rw [← hEq2 hpG] at h2
  rw [← partialV_congr hEq2 hpG] at h3
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hE16 := hE.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨_,_,_,hce0,hce1,_⟩ := rrP_parameterShifts hc0 hc1 hE.1.le hE16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hce0])
  have hceAbs : |cEps c eps| ≤ 1 := by
    have hceSq : (cEps c eps)^2 ≤ 1 := hce1.trans hc1.le
    nlinarith only [hceSq,abs_nonneg (cEps c eps),sq_abs (cEps c eps)]
  have hG0 : G ⊆ D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt
      (vCurveEps_neg c L eps q.1 hL hce (hq.2.1.trans_lt ha.2))⟩
  have hs : IsDoubleNullSolution 3 L G S.OmegaEpsSq S.radiusEps S.phiEps := by
    simpa only [G,← hSE] using S.solutionEps
  have hout := pureVLogLapse_of_error hs hG0 hceAbs hpG h1 h2 h3
  change |partialV S.domainEps l p| ≤ _ ∧
    |partialV S.domainEps (partialV S.domainEps l) p| ≤ _ ∧
    |partialV S.domainEps (partialV S.domainEps (partialV S.domainEps l)) p| ≤ _
  rwa [hSE]

end CriticalCollapse.RiEps
