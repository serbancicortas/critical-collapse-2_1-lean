module

public import CriticalCollapse.Proofs.RiEps.ScalarThirdNumeratorOnSource
public import CriticalCollapse.Proofs.RiEps.ThirdScalarConeOnSource
public import CriticalCollapse.Proofs.RiEps.ThirdScalarRadialTransport
public import CriticalCollapse.Proofs.RiEps.GeometricScales

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter DoubleNull NCData GammaCe Ri211 Elem
open scoped Topology

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, BC3-in): the third
outgoing scalar derivative on the initial slice above the
characteristic is bounded uniformly in epsilon on the common
difference range. Continuity of the frozen jet includes the upper
graph endpoint. -/
theorem rieBC3_initialThirdScalar_aboveCEps_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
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
      ∀ v : ℝ, (uIn,v) ∈ D → uEps eps < v →
        |partialV D (partialV D (partialV D S.phiEps)) (uIn,v)| ≤ C := by
  obtain ⟨N,hN,UN,hUN,e,he,HN⟩ := rieBC3_thirdScalarNumerator_onSource hn hL heta
  obtain ⟨J,hJ,UJ,hUJ,HJ⟩ := rieBC3_thirdScalar_onCEps_fromSource hn hL
  obtain ⟨UT,hUT,HT⟩ := rieBC3_thirdScalar_aboveCharacteristic_of_rows hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨K,hK,_,_,HK⟩ := epsilonCurveCoefficient_bounds hn hL
  let U := min UN (min UJ (min UT UO))
  refine ⟨U,lt_min hUN (lt_min hUJ (lt_min hUT.1 hUO.1)),e,he,?_⟩
  intro uIn hu
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let d := K*|uIn|^(x+2)
  let C := J/d^3+4*(N/d^5)
  have hd : 0 < d := mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro c hc eps heps S hDB hDE hdB hdE D v hp hv
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have he' : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨heps.1,heps.2.trans_le (min_le_min_right _ he.2)⟩
  have he16 : eps ≤ 1/16 := he'.2.le.trans (min_le_left _ _)
  let b := uEps eps
  let z := vCurveEps c L eps uIn
  let E := regionIEps uIn b c L eps
  have hEndU : uIn < b := (HO c hc uIn (liftU (by simp [U,min_le_iff])) eps he').1
  have hdEq : S.domainEps = E := hDE
  have hpE : (uIn,v) ∈ E := hdEq ▸ hp
  have hvz : v ≤ z := hpE.2.2.2
  have hbz : b < z := hv.trans_le hvz
  have hb0 : b < 0 := uEps_neg heps.1
  have hu1 : |uIn| ≤ 1 := by
    have h : U ≤ UO := by simp [U,min_le_iff]
    have h' := h.trans (hUO.2.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    rw [abs_of_neg hu.2]
    linarith only [h',hu.1]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hce2 : (cEps c eps)^2 ≤ x := by
    change (cEps c eps)^2 ≤ (2*(n:ℝ)-1)/(2*(n:ℝ))
    rw [← hc, cEps,mul_pow]
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [heps.1,he16]) (sq_nonneg c)).trans_eq (one_mul _)
  have hmap (t : ℝ) (ht : t ∈ Icc b z) : (uIn,t) ∈ E :=
    ⟨le_rfl,hEndU.le,hEndU.le.trans ht.1,ht.2⟩
  have hscale (t : ℝ) (ht : t ∈ Icc b z) : d ≤ |t| := by
    have hr := epsilonRegion_mem_lowerCurve hK (HK c eps hc heps.1.le he16).1
      hce hce2 hb0 (hmap t ht) hu1
    have ht' : t ≤ -d := hr.2.2.2
    rw [abs_of_neg (ht'.trans_lt (neg_neg_of_pos hd))]
    linarith only [ht']
  have hPow : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by unfold alphaEps; positivity
  have hcurve (s : ℝ) (hs : s ∈ Icc uIn b) : z ≤ vCurveEps c L eps s := by
    have habs : |s| ≤ |uIn| := by
      rw [abs_of_neg (hs.2.trans_lt hb0),abs_of_neg hu.2]
      exact neg_le_neg hs.1
    have hk' := (RrChainA.rrP_curveCoefficient_pos (c := c) (eps := eps) hL).le
    have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs hPow) hk'
    simpa only [z,vCurveEps,curveCoeffEps,neg_mul] using neg_le_neg hh
  have hN' := HN c hc uIn (liftU (min_le_left _ _)) eps heps S hDB hDE hdB hdE
  have hJ' := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps ⟨heps.1,he16⟩ S hDB hdB
  have bound (t : ℝ) (ht : t ∈ Ioo b z) :
      |partialV D (partialV D (partialV D S.phiEps)) (uIn,t)| ≤ C := by
    have hs (s : ℝ) (hs : s ∈ Icc uIn b) : (s,t) ∈ E :=
      ⟨hs.1,hs.2,hs.2.trans ht.1.le,ht.2.le.trans (hcurve s hs)⟩
    have hN'' (s : ℝ) (h : s ∈ Icc uIn b) := hN' (s,t) (hdEq.symm ▸ hs s h) ht.1.le
    have hJ'' := hJ' t ⟨ht.1.le,ht.2.le.trans (hcurve b ⟨hEndU.le,le_rfl⟩)⟩
    have hmin := hscale t ⟨ht.1.le,ht.2.le⟩
    have hJbound := hJ''.trans (div_le_div_of_nonneg_left hJ.le (by positivity)
      (pow_le_pow_left₀ hd.le hmin 3))
    have hTransport := HT c hc uIn (liftU (by simp [U,min_le_iff])) eps he'
      (O := S.OmegaEpsSq) (r := S.radiusEps) (phi := S.phiEps)
      (hDE ▸ S.solutionEps) (hDE ▸ hdE) ⟨le_rfl,hEndU.le⟩ ht.1 ht.2
      (M := N/d^5) (C := J/d^3)
    rw [← hDE] at hTransport
    have hT := hTransport (by positivity)
      (fun s hs => (hN'' s hs).1) hJbound
      (fun s hs => (hN'' s hs).2.trans (div_le_div_of_nonneg_left hN.le (by positivity)
        (pow_le_pow_left₀ hd.le hmin 5)))
    exact hT.trans (max_le (by dsimp [C]; linarith only [show 0 ≤ 4*(N/d^5) by positivity])
      (by dsimp [C]; linarith only [show 0 ≤ J/d^3 by positivity]))
  have hcD := S.solutionEps.2.1
  have hcont : ContinuousOn (fun t => |partialV D (partialV D (partialV D S.phiEps)) (uIn,t)|) (Icc b z) :=
    ((contDiffOn_partialV (n := 0)
      (contDiffOn_partialV (n := 1)
        (contDiffOn_partialV (n := 2) S.solutionEps.2.2.2.2.1 hcD) hcD) hcD).continuousOn.abs.comp
        (by fun_prop) (fun t ht => hdEq.symm ▸ hmap t ht))
  have hvcl : v ∈ closure (Ioo b z) := by rw [closure_Ioo hbz.ne]; exact ⟨hv.le,hvz⟩
  letI : NeBot (𝓝[Ioo b z] v) := mem_closure_iff_nhdsWithin_neBot.mp hvcl
  exact le_of_tendsto ((hcont v ⟨hv.le,hvz⟩).mono Ioo_subset_Icc_self)
    (eventually_mem_nhdsWithin.mono bound)

end CriticalCollapse.RiEps
