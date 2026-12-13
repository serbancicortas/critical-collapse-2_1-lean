module

public import CriticalCollapse.Proofs.Ria279.CentrePowerSix
public import CriticalCollapse.Proofs.Ria279.C3PhiCentreAlgebraSix
public import CriticalCollapse.Proofs.Ria279.C3PhiWeightedCentreFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt LocRi191 Rij276

/-- Graph node P:main-proposition-region-i#c3-phi-estimates,
weighted fourth derivative on Gamma (arXiv v1 L.1177–1181,L1204):
source smoothness and the vanishing 3-jet imply that the actual
within-domain mixed weighted fourth derivative is zero at the centre. -/
theorem ribC3phi_weightedFourth_centre6 {D : Set (ℝ × ℝ)} {u v : ℝ}
    (huv : u < v) {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 4 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hgeo : ∀ q ∈ centreTriangle u v, (q.2-q.1)/4 ≤ r q)
    (hz : ∀ t ∈ Icc u v, f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialV D f) (t,t) = 0 ∧
      partialV D (partialV D (partialV D f)) (t,t) = 0)
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle u v) (hrp : r p = 0) :
    partialU D (partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q)))) p = 0 := by
  obtain ⟨A,hA,hpow⟩ := centrePower_four6 hD hf hsub hz
  have hrv := contDiffOn_partialV (n := 2) hr hD
  have hrvv := contDiffOn_partialV (n := 1) hrv hD
  have hrvvv := contDiffOn_partialV (n := 0) hrvv hD
  let G := fun q => |r q|+|partialV D r q|+|partialV D (partialV D r) q|+
    |partialV D (partialV D (partialV D r)) q|
  have cG : ContinuousOn G (centreTriangle u v) :=
    ((((hr.continuousOn.mono hsub).abs.add (hrv.continuousOn.mono hsub).abs).add
      (hrvv.continuousOn.mono hsub).abs).add (hrvvv.continuousOn.mono hsub).abs)
  obtain ⟨M,hM⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn cG
  let B := |M|+1
  let C := 256*A
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hr0 (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) : 0 ≤ r q := by
    linarith only [hgeo q hq,hq.2.1]
  have hb (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      r q ≤ B ∧ |partialV D r q| ≤ B ∧ |partialV D (partialV D r) q| ≤ B ∧
      |partialV D (partialV D (partialV D r)) q| ≤ B := by
    have hh := hM q hq
    rw [Real.norm_eq_abs] at hh
    have hh' : G q ≤ B := (le_abs_self _).trans (hh.trans (by dsimp only [B]; linarith only [le_abs_self M]))
    dsimp only [G] at hh'
    have h0 := abs_nonneg (r q)
    have h1 := abs_nonneg (partialV D r q)
    have h2 := abs_nonneg (partialV D (partialV D r) q)
    have h3 := abs_nonneg (partialV D (partialV D (partialV D r)) q)
    exact ⟨by linarith only [hh',h0,h1,h2,h3,le_abs_self (r q)],
      by linarith only [hh',h0,h1,h2,h3],by linarith only [hh',h0,h1,h2,h3],
      by linarith only [hh',h0,h1,h2,h3]⟩
  have hpowers (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      |f q| ≤ C*(r q)^4 ∧ |partialV D f q| ≤ C*(r q)^3 ∧
      |partialV D (partialV D f) q| ≤ C*(r q)^2 ∧
      |partialV D (partialV D (partialV D f)) q| ≤ C*r q := by
    have hgap : q.2-q.1 ≤ 4*r q := by linarith only [hgeo q hq]
    have hn := hr0 q hq
    obtain ⟨h0,h1,h2,h3⟩ := hpow q hq
    have p4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hq.2.1) hgap 4) hA
    have p3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hq.2.1) hgap 3) hA
    have p2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hq.2.1) hgap 2) hA
    have p1 := mul_le_mul_of_nonneg_left hgap hA
    have n3 : 0 ≤ A*(r q)^3 := by positivity
    have n2 : 0 ≤ A*(r q)^2 := by positivity
    have n1 : 0 ≤ A*r q := by positivity
    dsimp only [C]
    exact ⟨by nlinarith only [h0,p4],by nlinarith only [h1,p3,n3],
      by nlinarith only [h2,p2,n2],by nlinarith only [h3,p1,n1]⟩
  have hcubic (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      |f q| ≤ (C*B)*(r q)^3 ∧ |partialV D f q| ≤ (C*B)*(r q)^2 ∧
      |partialV D (partialV D f) q| ≤ (C*B)*r q := by
    have hn := hr0 q hq
    have hqb := (hb q hq).1
    have h0 := mul_le_mul_of_nonneg_left hqb (show 0 ≤ C*(r q)^3 by positivity)
    have h1 := mul_le_mul_of_nonneg_left hqb (show 0 ≤ C*(r q)^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hqb (show 0 ≤ C*r q by positivity)
    exact ⟨by nlinarith only [(hpowers q hq).1,h0],
      by nlinarith only [(hpowers q hq).2.1,h1],by nlinarith only [(hpowers q hq).2.2.1,h2]⟩
  let w := fun q => Real.sqrt (r q)*f q
  have hz3 (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) (hzq : r q = 0) :
      partialV D (partialV D (partialV D w)) q = 0 :=
    (ribC3phi_weightedThird_centre5 huv hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
      hsub (mul_nonneg hC hB) hB hr0 (fun z hz => (hb z hz).1)
      (fun z hz => (hb z hz).2.1) (fun z hz => (hb z hz).2.2.1) hcubic hq hzq).2
  have hw3 (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      |partialV D (partialV D (partialV D w)) q| ≤
        (C*(1+2*B+3*B^2+3*B^3))*Real.sqrt (r q)*r q := by
    by_cases heq : r q = 0
    · rw [hz3 q hq heq,heq,Real.sqrt_zero]
      simp only [abs_zero,mul_zero,le_refl]
    · have hpos : 0 < r q := lt_of_le_of_ne (hr0 q hq) (Ne.symm heq)
      have hs : (Real.sqrt (r q))^2 = r q := Real.sq_sqrt (hr0 q hq)
      have hs4 : (Real.sqrt (r q))^4 = (r q)^2 := by rw [show (Real.sqrt (r q))^4 = ((Real.sqrt (r q))^2)^2 by ring,hs]
      have hs6 : (Real.sqrt (r q))^6 = (r q)^3 := by rw [show (Real.sqrt (r q))^6 = ((Real.sqrt (r q))^2)^3 by ring,hs]
      have hs8 : (Real.sqrt (r q))^8 = (r q)^4 := by rw [show (Real.sqrt (r q))^8 = ((Real.sqrt (r q))^2)^4 by ring,hs]
      have hh := ribC3phi_weightedThird_bound6 (Real.sqrt_pos.mpr hpos) hC hB
        (by simpa only [hs] using (hb q hq).1)
        (by simpa only [hs8] using (hpowers q hq).1)
        (by simpa only [hs6] using (hpowers q hq).2.1)
        (by simpa only [hs4] using (hpowers q hq).2.2.1)
        (by simpa only [hs] using (hpowers q hq).2.2.2)
        (hb q hq).2.1 (hb q hq).2.2.1 (hb q hq).2.2.2
        (sqrtProduct_thirdV5 hD hr (hf.of_le (by norm_num)) (hsub hq) hpos)
      have hs3 : (Real.sqrt (r q))^3 = Real.sqrt (r q)*r q := by
        rw [show (Real.sqrt (r q))^3 = Real.sqrt (r q)*(Real.sqrt (r q))^2 by ring,hs]
      simpa only [hs3,mul_assoc] using hh
  exact (weightedHigherCentre_zeroPartials huv hD (hr.of_le (by norm_num)) hsub hr0 hw3 hp hrp (hz3 p hp hrp)).1

end CriticalCollapse.Ria279
