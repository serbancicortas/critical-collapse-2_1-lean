module

public import CriticalCollapse.Proofs.RrChainA.AnomalyUpper
public import CriticalCollapse.Proofs.Prio7.RegionIPositivity

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem Rrx294 Ri211 Riabc272 Ria279 RrChainA

/-- RR-F1-CH-DEF: the three anomaly bounds and the logarithmic size cap
use the same inherited uniform Prop. 3.1 cutoff. -/
theorem rrF1ChDef_uniformRegionIAnomaly {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ C > 0, ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) Ω r φ →
      HasCenterData (regionK (c^2) (curveCoeffEps c Λ 0) uIn) (phiCenterLog c) Ω r φ →
      ∀ eps ∈ Icc (0 : ℝ) 1, ∀ p ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn,
      let D := regionK (c^2) (curveCoeffEps c Λ 0) uIn
      |eps*(2-eps)*Real.log (2*partialV D r p)| ≤ C*eps*|p.1|^(2-c^2*(c^2+1)) ∧
      |eps*(2-eps)*(partialV D (partialV D r) p/partialV D r p)| ≤
        C*eps*|p.1|^(c^2+2)*|p.2|^(-c^2-1) ∧
      |eps*(2-eps)*(partialV D (partialV D (partialV D r)) p/partialV D r p-
        (partialV D (partialV D r) p/partialV D r p)^2)| ≤
        C*eps*|p.1|^(c^2+2)*|p.2|^(-c^2-2) ∧
      |eps*(2-eps)*Real.log (2*partialV D r p)| ≤ Real.log 2 := by
  obtain ⟨C0,hC0,B,hB,U,hU,hU1,HB⟩ := rr63aU_estimates7 hn hΛ
  obtain ⟨Klo,hKlo,Khi,hKhi,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let M := max 1 Klo⁻¹
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := 8*B+32*B^2*M
  have hC : 0 < C := by dsimp [C]; positivity
  have h8 : 8*B ≤ C := by
    dsimp only [C]
    have hh : 0 ≤ 32*B^2*M := by positivity
    linarith only [hh]
  refine ⟨U,hU,hU1,C,hC,?_⟩
  intro c uIn hc huIn hcut Ω r φ hs hd eps heps p hp D
  have he0 : 0 ≤ eps := heps.1
  have he1 : eps ≤ 1 := heps.2
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hK := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
  have hparam : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have H := HB c (curveCoeffEps c Λ 0) uIn hparam huIn hcut Ω r φ hs hd
  have hgeom := (H.2.2.1.1 p hp).1
  have hrv0 := hgeom.1
  have hrv1 := hgeom.2.1
  have hr0 : 0 ≤ r p := (hd.1 p hp).1
  have hv : p.2 < 0 := hp.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  have hUp : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hVp : 0 < |p.2| := abs_pos.mpr hv.ne
  have hUcut : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hp.2.1,abs_of_neg huIn]
    linarith [hp.1]
  have hUone : |p.1| ≤ 1 := hUcut.trans (hcut.trans hU1)
  have hrU : r p ≤ |p.1| := by
    have hupp := hgeom.2.2.2.2.2.1
    rw [abs_of_neg hp.2.1]
    linarith only [hupp,hv,hp.2.2.1]
  have herr := (H.1 p hp).2.2.2.2.2.2.2.1
  have hr2 := (H.2.2.1.2.1 p hp).2.2.2.2
  have hr3 := (H.2.2.2.1 p hp).2.2.2.2.2.2.1
  have hKpow : (curveCoeffEps c Λ 0)^(-c^2) ≤ M := by
    by_cases hK1 : 1 ≤ curveCoeffEps c Λ 0
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1 (by nlinarith)).trans (le_max_left _ _)
    · have hh := Real.rpow_le_rpow_of_exponent_ge hK (lt_of_not_ge hK1).le
        (show -1 ≤ -c^2 by linarith)
      rw [Real.rpow_neg_one] at hh
      exact hh.trans ((inv_le_inv₀ hK hKlo).2 (HK c 0 hc (by norm_num) (by norm_num)).1 |>.trans (le_max_right _ _))
  have hsmall : (r p)^2*(|p.1|/|p.2|)^(c^2) ≤ M := by
    have hrSq := pow_le_pow_left₀ hr0 hrU 2
    have hw := riaEs_region_weight (sq_nonneg c) hK hp
    have hexp : 0 ≤ 2-c^2*(c^2+1) := by
      have hh := mul_nonneg (show 0 ≤ 1-c^2 by linarith) (show 0 ≤ c^2+2 by positivity)
      nlinarith only [hh]
    have hp1 := Real.rpow_le_one hUp.le hUone hexp
    calc
      _ ≤ |p.1|^2*(|p.1|/|p.2|)^(c^2) := mul_le_mul_of_nonneg_right hrSq (by positivity)
      _ ≤ epsilonK (c^2) (curveCoeffEps c Λ 0) p.1 := hw
      _ ≤ (curveCoeffEps c Λ 0)^(-c^2) := by
        dsimp only [epsilonK]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ (curveCoeffEps c Λ 0)^(-c^2))
      _ ≤ M := hKpow
  have hw1 : r p*(|p.1|/|p.2|)^(c^2+1) ≤ |p.1|^(c^2+2)*|p.2|^(-c^2-1) := by
    have hh := mul_le_mul_of_nonneg_right hrU
      (Real.rpow_nonneg (div_nonneg hUp.le hVp.le) (c^2+1))
    have heq : |p.1| *(|p.1|/|p.2|)^(c^2+1) = |p.1|^(c^2+2)*|p.2|^(-c^2-1) := by
      calc
        _ = |p.1|^(1 : ℝ)*(|p.1|^(c^2+1)*|p.2|^(-(c^2+1))) := by
          rw [Real.rpow_one,Real.div_rpow hUp.le hVp.le,Real.rpow_neg hVp.le]
          ring
        _ = _ := by
          rw [← mul_assoc,← Real.rpow_add hUp]
          congr 2 <;> ring
    exact hh.trans_eq heq
  have hr2sharp : |partialV D (partialV D r) p| ≤ B*(|p.1|^(c^2+2)*|p.2|^(-c^2-1)) := by
    have hh := mul_le_mul_of_nonneg_left hw1 hB.le
    nlinarith only [hr2,hh]
  have hr2sq : |partialV D (partialV D r) p|^2 ≤
      B^2*M*(|p.1|^(c^2+2)*|p.2|^(-c^2-2)) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hr2 2
    have heq : (B*r p*(|p.1|/|p.2|)^(c^2+1))^2 =
        B^2*((r p*(|p.1|/|p.2|)^(c^2+1))^2) := by ring
    rw [heq,RrChainA.rrF1H_squareWeight hUp hVp] at hh
    have hmono := mul_le_mul_of_nonneg_left hsmall
      (show 0 ≤ B^2*(|p.1|^(c^2+2)*|p.2|^(-c^2-2)) by positivity)
    nlinarith only [hh,hmono]
  have h0 := RrChainA.rrF1H_zeroBound heps.1 heps.2 hrv0 hrv1 herr
  have h1 : |eps*(2-eps)*(partialV D (partialV D r) p/partialV D r p)| ≤
      8*eps*(B*(|p.1|^(c^2+2)*|p.2|^(-c^2-1))) := by
    have hd0 : 0 < partialV D r p := by linarith only [hrv0]
    have hBp : 0 ≤ B*(|p.1|^(c^2+2)*|p.2|^(-c^2-1)) := by positivity
    have hq : |partialV D (partialV D r) p/partialV D r p| ≤
        4*(B*(|p.1|^(c^2+2)*|p.2|^(-c^2-1))) := by
      rw [abs_div,abs_of_pos hd0,div_le_iff₀ hd0]
      have hh := mul_nonneg hBp (show 0 ≤ partialV D r p-1/4 by linarith only [hrv0])
      nlinarith only [hr2sharp,hh]
    have hcoeff0 : 0 ≤ eps*(2-eps) := mul_nonneg heps.1 (by linarith [heps.2])
    have hcoeff : eps*(2-eps) ≤ 2*eps := by nlinarith only [sq_nonneg eps]
    rw [abs_mul,abs_of_nonneg hcoeff0]
    have hh := mul_le_mul hcoeff hq (abs_nonneg _) (show 0 ≤ 2*eps by positivity)
    nlinarith only [hh]
  have h2 := RrChainA.rrF1H_secondBound (r2 := partialV D (partialV D r) p)
    (r3 := partialV D (partialV D (partialV D r)) p) heps.1 heps.2 hrv0
  refine ⟨h0.trans ?_,?_,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right h8
      (show 0 ≤ eps*|p.1|^(2-c^2*(c^2+1)) by positivity)
    nlinarith only [hh]
  · have hh := mul_le_mul_of_nonneg_right h8
      (show 0 ≤ eps*(|p.1|^(c^2+2)*|p.2|^(-c^2-1)) by positivity)
    nlinarith only [h1,hh]
  · have hh1 := mul_le_mul_of_nonneg_left hr3 (show 0 ≤ 8*eps by positivity)
    have hh2 := mul_le_mul_of_nonneg_left hr2sq (show 0 ≤ 32*eps by positivity)
    dsimp only [C]
    nlinarith only [h2,hh1,hh2]

  · have hvpos : 0 < 2*partialV D r p := by linarith only [hrv0]
    have hlo := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹)
      (show (2:ℝ)⁻¹ ≤ 2*partialV D r p by linarith only [hrv0])
    have hhi := Real.log_le_log hvpos
      (show 2*partialV D r p ≤ 2 by linarith only [hrv1])
    rw [Real.log_inv] at hlo
    have hlog : |Real.log (2*partialV D r p)| ≤ Real.log 2 := abs_le.mpr ⟨hlo,hhi⟩
    have hefac0 : 0 ≤ eps*(2-eps) := mul_nonneg he0 (by linarith only [he1])
    have hefac1 : eps*(2-eps) ≤ 1 := by nlinarith only [sq_nonneg (eps-1)]
    rw [abs_mul,abs_of_nonneg hefac0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hefac1).trans hlog

/-- P63–65-RERUNS §§2.9 and 3.1: select the inherited Prop. 3.1
cutoff whose bounds give the size of the outgoing anomaly. -/
noncomputable def rr63RegionICutoff {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) : ℝ :=
  Classical.choose (rrF1ChDef_uniformRegionIAnomaly hn hL)

/-- RR-F1-CH-DEF: anomaly and lapse multiplier bounds on the selected
Region I cutoff. -/
theorem rrF1ChDef_regionIAnomaly {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ rr63RegionICutoff hn hΛ →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) Ω r φ →
      HasCenterData (regionK (c^2) (curveCoeffEps c Λ 0) uIn) (phiCenterLog c) Ω r φ →
      ∀ eps ∈ Icc (0 : ℝ) 1, ∀ p ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn,
      let D := regionK (c^2) (curveCoeffEps c Λ 0) uIn
      |eps*(2-eps)*Real.log (2*partialV D r p)| ≤ C*eps*|p.1|^(2-c^2*(c^2+1)) ∧
      |eps*(2-eps)*(partialV D (partialV D r) p/partialV D r p)| ≤
        C*eps*|p.1|^(c^2+2)*|p.2|^(-c^2-1) ∧
      |eps*(2-eps)*(partialV D (partialV D (partialV D r)) p/partialV D r p-
        (partialV D (partialV D r) p/partialV D r p)^2)| ≤
        C*eps*|p.1|^(c^2+2)*|p.2|^(-c^2-2) ∧
      |eps*(2-eps)*Real.log (2*partialV D r p)| ≤ Real.log 2 :=
  (Classical.choose_spec (rrF1ChDef_uniformRegionIAnomaly hn hΛ)).2.2

end CriticalCollapse.RrChainB
