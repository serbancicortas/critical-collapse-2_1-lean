module

public import CriticalCollapse.Proofs.RiEps.ThirdScalarInitialOnSource
public import CriticalCollapse.Proofs.RiEps.BondiInitialThroughTwoOnSource
public import CriticalCollapse.Proofs.RiEps.BondiInitialBeforeCharacteristic

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, BC3-in): initial-slice
scalar bounds for radial orders zero through three on the full
actual Bondi image within the common difference range. The
characteristic, the centre and the upper graph are included. -/
theorem rieBC3_initialCubic_onSource {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radiusEps
      let BE := chart '' D
      let f := fun q => S.phiEps (Function.invFunOn chart D q)
      ∀ v : ℝ, (uIn,v) ∈ D →
        |f (chart (uIn,v))| ≤ C ∧
        |partialV BE f (chart (uIn,v))| ≤ C ∧
        |partialV BE (partialV BE f) (chart (uIn,v))| ≤ C ∧
        |partialV BE (partialV BE (partialV BE f)) (chart (uIn,v))| ≤ C := by
  let theta := 1/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) := ⟨by dsimp [theta]; positivity,le_rfl⟩
  have heta : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨one_pos,le_rfl⟩
  obtain ⟨UT,hUT,eT,heT,HT⟩ := rieBC3_initialThirdScalar_aboveCEps_onSource hn hL heta
  obtain ⟨T0,hT0,UL,hUL,eL,heL,HL⟩ := rieBC3_initialConeThroughTwo_onSource hn hL
  obtain ⟨UB,hUB,HB⟩ := rieBC3_initialCone_beforeCEps hn hL
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieBC3_thirdRadius_aboveCEps_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := RrChainB.rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨K,hK,_,_,HK⟩ := epsilonCurveCoefficient_bounds hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hgap : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow T0 (2-x*(x+1)) hT0.le hgap
  let U := min UT (min UL (min UB (min UR (min UM (min UJ UA)))))
  let e := min eT (min eL (min eR eM))
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heT.2
  refine ⟨U,lt_min hUT (lt_min hUL (lt_min hUB.1 (lt_min hUR (lt_min hUM (lt_min hUJ.1 hUA))))),
    e,⟨lt_min heT.1 (lt_min heL.1 (lt_min heR.1 heM)),he16'⟩,?_⟩
  intro uIn hu
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {eps Z : ℝ} (he : eps ∈ Ioo 0 (min e (eps1 uIn))) (h : e ≤ Z) :
      eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨T,hT,HT'⟩ := HT uIn (liftU (min_le_left _ _))
  obtain ⟨B,hB,HB'⟩ := HB uIn (liftU (by simp [U,min_le_iff]))
  obtain ⟨A,hA,HA'⟩ := HL uIn (liftU (by simp [U,min_le_iff]))
  let d := K*|uIn|^(x+2)
  let C3 := 64*(T+3*(M/d^2)*A+(R/d^2)*A)
  let C := B+A+C3
  have hd : 0 < d := by dsimp [d]; positivity [abs_pos.mpr hu.2.ne]
  have hC3 : 0 < C3 := by dsimp [C3]; positivity
  have hBC : B ≤ C := by dsimp only [C]; linarith only [hA,hC3]
  have hAC : A ≤ C := by dsimp only [C]; linarith only [hB,hC3]
  have h3C : C3 ≤ C := by dsimp only [C]; linarith only [hA,hB]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro c hc eps heps S hDB hDE hdB hdE D chart BE f v hp
  have he' := liftE heps he16'
  rcases le_or_gt v (uEps eps) with hv | hv
  · have H := HB' c hc eps he' S hDB hDE hdB (hDE ▸ hdE) v (hDE ▸ hp) hv
    rw [← hDE] at H
    exact ⟨H.1.trans hBC,H.2.1.trans hBC,H.2.2.1.trans hBC,H.2.2.2.trans hBC⟩
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T0) := by
    have hU' : U ≤ UA := by simp [U,min_le_iff]
    have huA : |uIn| ≤ UA := by rw [abs_of_neg hu.2]; linarith only [hu.1,hU']
    have hb := HA |uIn| ⟨abs_nonneg _,huA⟩
    rw [hc]
    exact (le_div_iff₀ (show 0 < 2*T0 by positivity)).2 (by nlinarith only [hb])
  have hL0 := HA' c hc hsmall eps (liftE heps (by simp [e,min_le_iff])) S hDB hDE hdB hdE v hp
  have hThird := HT' c hc eps (liftE heps (min_le_left _ _)) S hDB hDE hdB hdE v hp hv
  have hR3 := HR c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE heps (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE (uIn,v) hp hv.le
  have hm := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE heps (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE (uIn,v) hp
  have hj := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps he' S hDB hDE hdB hdE
  have hP := hm.2.2.1
  let P := partialV D S.radiusEps (uIn,v)
  let Q := partialV D (partialV D S.radiusEps) (uIn,v)
  let J := partialV D (partialV D (partialV D S.radiusEps)) (uIn,v)
  have hp0 : 0 < P := (by norm_num : (0:ℝ) < 1/4).trans_le hP.1
  have hp1 : P ≤ 1 := hP.2.trans (by norm_num)
  have hI : P⁻¹ ≤ 4 := by
    have hh := (inv_le_inv₀ hp0 (by norm_num : (0:ℝ) < 1/4)).2 hP.1
    norm_num at hh
    exact hh
  have he16 := he'.2.le.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hcE : (cEps c eps)^2 ≤ x := by
    change (cEps c eps)^2 ≤ (2*(n:ℝ)-1)/(2*(n:ℝ))
    rw [← hc,cEps,mul_pow]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [heps.1,he16]) (sq_nonneg c)).trans_eq (one_mul _)
  have hU1 : U ≤ 1 := (show U ≤ UB by simp [U,min_le_iff]).trans hUB.2
  have hu1 : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu.1,hU1]
  have hdom : (uIn,v) ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have hh := epsilonRegion_mem_lowerCurve hK (HK c eps hc heps.1.le he16).1
    hce hcE (uEps_neg heps.1) hdom hu1
  have hNeg : v ≤ -d := hh.2.2.2
  have hv0 : v < 0 := hNeg.trans_lt (neg_neg_of_pos hd)
  have hV0 := abs_pos.mpr hv0.ne
  have hdV : d ≤ |v| := by rw [abs_of_neg hv0]; linarith only [hNeg]
  have hXV : 1 ≤ |uIn/v| := by
    rw [abs_div,le_div_iff₀ hV0,one_mul,abs_of_neg hu.2,abs_of_neg hv0]
    exact neg_le_neg hdom.2.2.1
  have hTheta : theta ≤ 1 := ht.2.trans ((div_le_one (by positivity)).2 (by
    have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith))
  have hX' : |uIn/v|^theta ≤ |v|⁻¹ := by
    calc
      _ ≤ |uIn/v|^1 := Real.rpow_le_rpow_of_exponent_le hXV hTheta
      _ ≤ _ := by rw [Real.rpow_one,abs_div,div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hV0.le) hu1
  have hQ : |Q| ≤ M/d^2 := by
    have h := hm.2.2.2.2.2.2.2.2.1
    change |Q| ≤ M/|v| *|uIn/v|^theta at h
    calc
      _ ≤ M/|v| *|v|⁻¹ := h.trans (by gcongr)
      _ = M/|v|^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left hM.le (by positivity) (pow_le_pow_left₀ hd.le hdV 2)
  have hJ : |J| ≤ R/d^2 := hR3.trans
    (div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_left₀ hd.le hdV 2))
  have hf := (hj.2.2.1 S.phiEps (by simp)).2 (uIn,v) hp
  let p := (uIn,v)
  let f1 := partialV BE f (chart p)
  let f2 := partialV BE (partialV BE f) (chart p)
  let f3 := partialV BE (partialV BE (partialV BE f)) (chart p)
  have ef1 : f1 = partialV D S.phiEps p/P := hf.2.1
  have ef2 : f2 = partialV D (partialV D S.phiEps) p/P^2-Q*partialV D S.phiEps p/P^3 :=
    hf.2.2.1
  have ef3 : f3 =
      partialV D (partialV D (partialV D S.phiEps)) p/P^3-
      3*Q*partialV D (partialV D S.phiEps) p/P^4-J*partialV D S.phiEps p/P^4+
      3*Q^2*partialV D S.phiEps p/P^5 := hf.2.2.2
  have ef : f3 = (partialV D (partialV D (partialV D S.phiEps)) p-3*P*Q*f2-J*f1)/P^3 := by
    rw [ef3,ef2,ef1]
    field_simp [hp0.ne']
    <;> ring
  have hNum : |partialV D (partialV D (partialV D S.phiEps)) p-3*P*Q*f2-J*f1| ≤
      T+3*(M/d^2)*A+(R/d^2)*A := by
    have h := abs_sub (partialV D (partialV D (partialV D S.phiEps)) p-3*P*Q*f2) (J*f1)
    refine h.trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),abs_of_pos hp0]
      have hAf : |f2| ≤ A := hL0.2.2
      calc
        _ ≤ T+3*1*(M/d^2)*A := by gcongr
        _ = _ := by ring
    · rw [abs_mul]
      have hAf : |f1| ≤ A := hL0.2.1
      gcongr
  have hLast : |f3| ≤ C3 := by
    rw [ef,abs_div,abs_of_pos (pow_pos hp0 _),div_eq_mul_inv,← inv_pow]
    calc
      _ ≤ (T+3*(M/d^2)*A+(R/d^2)*A)*4^3 := by gcongr
      _ = _ := by dsimp [C3]; ring
  exact ⟨hL0.1.trans hAC,hL0.2.1.trans hAC,hL0.2.2.trans hAC,hLast.trans h3C⟩

end CriticalCollapse.RiEps
