module

public import CriticalCollapse.Proofs.Ria279.C3WeakFive
public import CriticalCollapse.Proofs.Ria279.C3SourceIdentity
public import CriticalCollapse.Proofs.Ria279.LapseRestriction
public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula
public import CriticalCollapse.Proofs.Ria279.C2TransportSource
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact Ria279 Rij276

/-- Graph node R63B-4, K5g (RR-63B-STEPS §5.2). The exact
Raychaudhuri subtraction gives the third radius weight from the improved
scalar jets and the weakened second log-lapse error used by REVIEW K-1. -/
theorem r63b4_thirdRadiusPointwise {D : Set (ℝ × ℝ)} {Λ c C Q A J L M E : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hD0 : D ⊆ D0) (hp : p ∈ D)
    (hc : 1/2 ≤ c^2) (hc1 : c^2 ≤ 1) (hR : 0 ≤ r p) (hRU : r p ≤ |p.1|)
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    let X := (|p.1|/|p.2|)^(c^2)
    let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
    let f := fun q => φ q-phi c q
    let l := fun q => Real.log (Ω q)
    (r p)^2*X ≤ 1 → r p*|p.1| *Z*|p.2| ≤ 1 →
    |partialV D r p-1/2| ≤ C*(r p)^2*X →
    |r p-radius p| ≤ C*(r p)^3*X → |radius p| ≤ 2*r p →
    |partialV D f p| ≤ Q*(r p)^2*Z →
    |partialV D (partialV D f) p| ≤ A*r p*X/|p.2| →
    |partialV D (partialV D r) p| ≤ J*r p*(|p.1|/|p.2|)^(c^2+1) →
    |partialV D l p| ≤ L/|p.2| →
    |partialV D (partialV D l) p| ≤ M/|p.2|^2 →
    |partialV D (partialV D (logLapseError Ω c)) p| ≤ E*(|p.1|/|p.2|)^(c^2+2) →
    |partialV D (partialV D (partialV D r)) p| ≤
      ((C*(1+Q)^2+Q+Q^2/2)+2*(C*(1+Q)*(1+A)+2*Q*(1+A)+2*A)+
        (J*L+C*M+E/2))*(|p.1|/|p.2|)^(c^2+2) := by
  intro X Z f l hS₁ hS₂ hpR heR hrG hfv hfvv hrvv hl hlv hErr
  have hp₀ := hD0 hp
  have hU : 0 < |p.1| := abs_pos.mpr (hp₀.1.trans_lt hp₀.2).ne
  have hV : 0 < |p.2| := abs_pos.mpr hp₀.2.ne
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hp₀.2,abs_of_neg (hp₀.1.trans_lt hp₀.2)]
    exact neg_le_neg hp₀.1
  let W := (|p.1| *|p.2|)^(-(1:ℝ)/2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : Z = X*W := c2phiL_scalar_weight hU hV
  have hWsq : |p.1| *|p.2| *W^2 = 1 := by
    dsimp only [W]
    rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hU.le hV.le)]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hU hV).ne'
  have hScale : r p*X ≤ W := by
    have h := mul_le_mul_of_nonneg_right hS₂ hW
    rw [hZ] at h
    calc
      _ = (r p*|p.1| *(X*W)*|p.2|)*W := by
        linear_combination -(r p*X)*hWsq
      _ ≤ _ := by simpa only [one_mul] using h
  have hRef := garfExact_solution c 2 le_rfl
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hSubV : EqOn (partialV D (phi c)) (partialV D0 (phi c)) D := fun q hq =>
    Model2.partialV_subset hD0 hs.2.1 hq (hg2.differentiableOn (by norm_num) q (hD0 hq))
  have hSubVV : partialV D (partialV D (phi c)) p = partialV D0 (partialV D0 (phi c)) p := by
    rw [partialV_congr hSubV hp]
    exact Model2.partialV_subset hD0 hs.2.1 hp
      (differentiableWithinAt_partialV hg2 hRef.2.1 hp₀)
  have hAbsC : |c| ≤ 1 := by rwa [← sq_le_sq₀ (abs_nonneg c) zero_le_one,sq_abs,one_pow]
  have bg := GarfEight.garfEight_sourceBounds c hAbsC hp₀
  have hbg := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  have hgv : |partialV D (phi c) p| ≤ W := by
    rw [hSubV hp]
    simpa only [abs_mul] using bg.2.1
  have hgvv : |partialV D (partialV D (phi c)) p| ≤ W/|p.2| := by
    rw [hSubVV,← hbg.2.2.2]
    exact bg.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1
  have hErrorV : EqOn (partialV D f) (fun q => partialV D φ q-partialV D (phi c) q) D :=
    fun q hq => partialV_sub (hs.2.1 q hq) (hφ2.differentiableOn (by norm_num) q hq)
      ((hg2.mono hD0).differentiableOn (by norm_num) q hq)
  have hErrorVV : partialV D (partialV D f) p =
      partialV D (partialV D φ) p-partialV D (partialV D (phi c)) p := by
    rw [partialV_congr hErrorV hp]
    exact partialV_sub (hs.2.1 p hp) (differentiableWithinAt_partialV hφ2 hs.2.1 hp)
      (differentiableWithinAt_partialV (hg2.mono hD0) hs.2.1 hp)
  have hpv : |partialV D φ p| ≤ (1+Q)*W := by
    have hv₁ := hfv
    rw [hErrorV hp,hZ] at hv₁
    have hv₂ := mul_le_mul_of_nonneg_right hS₁ (show 0 ≤ Q*W by positivity)
    have ht := abs_add_le (partialV D φ p-partialV D (phi c) p) (partialV D (phi c) p)
    rw [sub_add_cancel] at ht
    nlinarith only [ht,hgv,hv₁,hv₂]
  have hpvv : |partialV D (partialV D φ) p| ≤ (1+A)*W/|p.2| := by
    have hv₁ := hfvv
    rw [hErrorVV] at hv₁
    have hv₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hA) hV.le
    have ht := abs_add_le
      (partialV D (partialV D φ) p-partialV D (partialV D (phi c)) p)
      (partialV D (partialV D (phi c)) p)
    rw [sub_add_cancel] at ht
    calc
      _ ≤ A*(r p*X)/|p.2|+W/|p.2| := ht.trans (add_le_add (hv₁.trans_eq (by ring)) hgvv)
      _ ≤ A*W/|p.2|+W/|p.2| := add_le_add hv₂ le_rfl
      _ = _ := by ring
  have hVf : |partialV D f p| ≤ Q*(r p)^2*X*W := by
    rw [hZ] at hfv
    exact hfv.trans_eq (by ring)
  have hRvv : |partialV D (partialV D r) p| ≤ J*r p*X*|p.1|/|p.2| := by
    have hweight : (|p.1|/|p.2|)^(c^2+1) = X*|p.1|/|p.2| := by
      dsimp only [X]
      rw [Real.rpow_add_one (div_pos hU hV).ne']
      ring
    exact hrvv.trans_eq (by rw [hweight]; ring)
  have hPow : (|p.1|/|p.2|)^(c^2+2) = X*(|p.1|/|p.2|)^2 := by
    dsimp only [X]
    rw [Real.rpow_add (div_pos hU hV),Real.rpow_two]
  have hl₂ : ContDiffOn ℝ 2 l D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlg₂ : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    (hRef.2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne')).mono hD0
  have hLogErr := ribLapse2_second_sub hs.2.1 hl₂ hlg₂ hp
  change partialV D (partialV D (logLapseError Ω c)) p = _ at hLogErr
  rw [hPow,hLogErr] at hErr
  have h := ribC3r_pointwise_weak (E := E) hR hU hV hRU hW hbg.1 hWsq hX hC hQ
    (by positivity) (by positivity) hA hJ hL hM hS₁ hpR heR hpv hpvv hgv hVf hfvv hrG
    hRvv hl hlv (hErr.trans_eq (by ring)) (ribC3r_sourceIdentity (c := c) hs hD0 hp)
  exact h.trans_eq (by rw [hPow]; ring)

end CriticalCollapse.Prio7
