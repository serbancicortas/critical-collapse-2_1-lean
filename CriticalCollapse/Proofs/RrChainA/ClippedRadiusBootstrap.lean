module

public import CriticalCollapse.Proofs.Ria279.ClippedConstantsEight
public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.Rij276.SourceGeometry

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact Ria279 Ri211 Riabc272

/-- R63B-3, RR-63B-STEPS L144–146: on the preliminary interval the
logarithmic outgoing radius error is controlled by the linear error. -/
theorem r63b3_logRadiusError {p : ℝ} (hp : 1/4 ≤ p) :
    |Real.log (2*p)| ≤ 4*|p-1/2| := by
  have hpos : 0 < 2*p := by linarith only [hp]
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hInv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hInv
  have hu : Real.log (2*p) ≤ 4*|p-1/2| := by
    have h := le_abs_self (p-1/2)
    have h0 := abs_nonneg (p-1/2)
    linarith only [hlog,h,h0]
  have hinv : (2*p)⁻¹-1 ≤ 4*|p-1/2| := by
    have hh := (div_le_iff₀ hpos).mpr
      (show 1-2*p ≤ (4*|p-1/2|)*(2*p) by
        have ha := neg_le_abs (p-1/2)
        have hm := mul_nonneg (show 0 ≤ 2*p-1/2 by linarith only [hp]) (abs_nonneg (p-1/2))
        nlinarith only [ha,hm])
    have he : (2*p)⁻¹-1 = (1-2*p)/(2*p) := by field_simp
    rw [he]
    exact hh
  exact abs_le.mpr ⟨by linarith only [hInv,hinv],hu⟩

/-- R63B-3, RR-63B-STEPS L144–146: the source curve bound converts the
weighted outgoing radius estimate to its uniform time power. One
common cutoff gives the A3 half-improvement simultaneously at every
admissible parameter. -/
theorem r63b3_clippedA3Absorption {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C ≥ 3, ∃ Q > 0, ∃ U > 0, U ≤ 1 ∧
      (∀ z ∈ campaignParameters n Λ, 2^60*radiusConstant Λ z.1 ≤ C) ∧
      ∀ c K uIn : ℝ, (c^2,K) ∈ campaignParameters n Λ →
        uIn < 0 → |uIn| ≤ U → ∀ p ∈ regionK (c^2) K uIn,
        C*((p.2-p.1)^2*(|p.1|/|p.2|)^(c^2)) ≤ Q*|p.1|^(2-alphaC c) ∧
        Q*|p.1|^(2-alphaC c) ≤ (1/2)*|p.1|^((2-alphaC c)/2) := by
  obtain ⟨C0,hC0,Q,hQ,U,hU,hU1,H⟩ := r63b3srcClipped_constants8 hn hΛ
  let C := 2^60*C0
  have hC : 3 ≤ C := by dsimp only [C]; nlinarith only [hC0]
  have hCnn : 0 ≤ C := by linarith only [hC]
  refine ⟨C,hC,Q,hQ,U,hU,hU1,?_,?_⟩
  · intro z hz
    exact mul_le_mul_of_nonneg_left (H z hz).1 (by positivity)
  intro c K uIn hpar huIn hu p hp
  have hparams := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hpar
  have hv := (Rij276.regionK_subset_D0 hparams.2.2 hp).2
  have hgap : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp.2.2.1
  have hgapU : p.2-p.1 ≤ |p.1| := by rw [abs_of_neg hp.2.1]; linarith only [hv]
  have hsq : (p.2-p.1)^2 ≤ |p.1|^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hgapU) (show 0 ≤ |p.1|+(p.2-p.1) by positivity)
    nlinarith only [hh]
  have hcur := riaEs_region_weight (sq_nonneg c) hparams.2.2 hp
  have hcoeff := (H (c^2,K) hpar).2.2.2.1
  have hCk : C*K^(-(c^2)) ≤ Q := by
    have hh : 0 ≤ C*K^(-(c^2)) := mul_nonneg hCnn (Real.rpow_nonneg hparams.2.2.le _)
    change 16*C*K^(-(c^2)) ≤ Q at hcoeff
    nlinarith only [hh,hcoeff]
  have hpower := Real.rpow_nonneg (abs_nonneg p.1) (2-alphaC c)
  have hbound : |p.1|^2*(|p.1|/|p.2|)^(c^2) ≤ K^(-(c^2))*|p.1|^(2-alphaC c) := hcur
  refine ⟨?_,?_⟩
  · calc
      C*((p.2-p.1)^2*(|p.1|/|p.2|)^(c^2)) ≤
          C*(|p.1|^2*(|p.1|/|p.2|)^(c^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (by positivity)) hCnn
      _ ≤ C*(K^(-(c^2))*|p.1|^(2-alphaC c)) := mul_le_mul_of_nonneg_left hbound hCnn
      _ ≤ Q*|p.1|^(2-alphaC c) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCk hpower
  · have habs : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hp.2.1,abs_of_neg huIn]
      exact neg_le_neg hp.1
    have hsmall := ((H (c^2,K) hpar).2.2.2.2.2.2.2 |p.1| (abs_nonneg _)
      (habs.trans hu)).2
    have hβeq : |p.1|^(2-alphaC c) = |p.1|^((2-alphaC c)/2)*|p.1|^((2-alphaC c)/2) := by
      rw [← Real.rpow_add (abs_pos.mpr hp.2.1.ne)]
      congr 1
      ring
    rw [hβeq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (abs_nonneg _) _)

end CriticalCollapse.RrChainA
