module

public import CriticalCollapse.Proofs.Ria279.LapseB19Source

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact Rij276 Ria279

/-- R63B-4 K5c (RR-63B-STEPS §5.2). The mixed second outgoing lapse
jet obeys the clean bulk estimate with the K4 and K5 scalar rows.
The physical first lapse bound contains the absorbed first anomaly. -/
theorem r63b4_secondLapseBulk {D : Set (ℝ × ℝ)}
    {Λ c Q A L : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hD0 : D ⊆ D0)
    (hp : p ∈ D) (hcl : p ∈ closure (interior D))
    (hc : 1/2 ≤ c^2) (hc1 : c^2 ≤ 1) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hR : 0 ≤ r p) (hRU : r p ≤ |p.1|) :
    let X := (|p.1|/|p.2|)^(c^2)
    let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
    let f := fun q => φ q-phi c q
    (r p)^2*X ≤ 1 → r p*|p.1| *Z*|p.2| ≤ 1 →
    |partialU D (partialV D f) p| ≤ Q*r p*Z →
    |partialV D f p| ≤ Q*(r p)^2*Z →
    |partialU D f p| ≤ Q*r p*Z*|p.2| →
    |partialV D (partialV D f) p| ≤ A*r p*X/|p.2| →
    |partialV D Ω p| ≤ L*X/|p.2| →
    |partialU D (partialV D (partialV D (logLapseError Ω c))) p| ≤
      (Q*(1+Q)+Q+Q*(1+A)+A+(|Λ|/2)*L)*X/|p.2| := by
  intro X Z f hS₁ hS₂ huvf hfv hfu hfvv hΩv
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
  have hSubU := Model2.partialU_subset hD0 hs.2.1 hp
    (hg2.differentiableOn (by norm_num) p hp₀)
  have hSubV : EqOn (partialV D (phi c)) (partialV D0 (phi c)) D := fun q hq =>
    Model2.partialV_subset hD0 hs.2.1 hq (hg2.differentiableOn (by norm_num) q (hD0 hq))
  have hSubUV : partialU D (partialV D (phi c)) p = partialU D0 (partialV D0 (phi c)) p := by
    rw [partialU_congr hSubV hp]
    exact Model2.partialU_subset hD0 hs.2.1 hp
      (differentiableWithinAt_partialV hg2 hRef.2.1 hp₀)
  have hSubVV : partialV D (partialV D (phi c)) p = partialV D0 (partialV D0 (phi c)) p := by
    rw [partialV_congr hSubV hp]
    exact Model2.partialV_subset hD0 hs.2.1 hp
      (differentiableWithinAt_partialV hg2 hRef.2.1 hp₀)
  have hAbsC : |c| ≤ 1 := by rwa [← sq_le_sq₀ (abs_nonneg c) zero_le_one,sq_abs,one_pow]
  have bg := GarfEight.garfEight_sourceBounds c hAbsC hp₀
  have hbg := c2phiMain_backgroundWeights (d := c^2) hV hVU (by linarith only [hc])
  have hgu : |partialU D (phi c) p| ≤ 1/|p.1| := by
    rw [hSubU]
    simpa only [Real.rpow_neg_one,one_div] using bg.1
  have hgv : |partialV D (phi c) p| ≤ W := by
    rw [hSubV hp]
    simpa only [abs_mul] using bg.2.1
  have hguv : |partialU D (partialV D (phi c)) p| ≤ W/|p.1| := by
    rw [hSubUV,← hbg.2.2.1]
    exact bg.2.2.1
  have hgvv : |partialV D (partialV D (phi c)) p| ≤ W/|p.2| := by
    rw [hSubVV,← hbg.2.2.2]
    exact bg.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hErrorV : EqOn (partialV D f) (fun q => partialV D φ q-partialV D (phi c) q) D :=
    fun q hq => partialV_sub (hs.2.1 q hq) (hφ2.differentiableOn (by norm_num) q hq)
      ((hg2.mono hD0).differentiableOn (by norm_num) q hq)
  have hErrorVV : partialV D (partialV D f) p =
      partialV D (partialV D φ) p-partialV D (partialV D (phi c)) p := by
    rw [partialV_congr hErrorV hp]
    exact partialV_sub (hs.2.1 p hp)
      (differentiableWithinAt_partialV hφ2 hs.2.1 hp)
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
  rw [hZ] at huvf hfv hfu
  have hv₁ : |partialU D (partialV D f) p| ≤ Q*r p*X*W := huvf.trans_eq (by ring)
  have hv₂ : |partialV D f p| ≤ Q*(r p)^2*X*W := hfv.trans_eq (by ring)
  have hu₁ : |partialU D f p| ≤ Q*r p*X*W*|p.2| := hfu.trans_eq (by ring)
  have hL3 : ContDiffOn ℝ 3 (logLapseError Ω c) D := by
    exact (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (((garfExact_solution c 3 (by norm_num)).2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne')).mono hD0)
  have hLV2 := contDiffOn_partialV (n := 2) hL3 hs.2.1
  rw [partialUV_comm_withinAt hs.2.1 hp (hLV2 p hp) hcl]
  exact ribLapse2_pointwise hU hV hR hRU hX hW hWsq hQ
    (by positivity) (by positivity) hA hL hv₁ hpv hguv hv₂ hu₁ hpvv hgu hfvv hΩv
    (ribLapse2_waveDerivative (c := c) (LocRi191.gtContU_solution_two hs) hD0 hs.2.2.2.2.1 hp hcl)

end CriticalCollapse.Prio7
