module

public import CriticalCollapse.Proofs.Ria279.ClippedStepZeroSeven
public import CriticalCollapse.Proofs.Ria279.Split

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact GarfR LocRi191 Ri211

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L157 (source L1099–1105):
the literal three interaction densities have their source power/log majorants
on Delta. Radius comparisons are derived on Delta from the error weights. -/
theorem r63b3srcClipped_sourceSplit7 {G : Set (ℝ × ℝ)} {Λ c C u v seam : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hc1 : c^2 < 1) (hC : 1 ≤ C)
    (hsmall : C*|u|^2*(|u|/|v|)^(c^2) ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hD0 : G ⊆ D0)
    (hsub : clippedDelta7 u v seam ⊆ G)
    (hp : ∀ p ∈ clippedDelta7 u v seam,
      |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) :
    let f := fun q => φ q-phi c q
    ∀ p ∈ clippedDelta7 u v seam, p.1 < p.2 →
      incomingII G r f c p ≤ 4*C*r p*
        (|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|partialU G f p| ∧
      outgoingII1 G r f c p ≤ 2*C*r p*
        (|p.1|^(c^2-1)*|p.2|^(-c^2))*|partialV G f p| ∧
      outgoingII2 G r f c p ≤ 2*C*Real.sqrt (|p.1|/|p.2|)*|partialV G f p| := by
  intro f p hpG hlt
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hdp := hsub hpG
  have hGeo := r63b3srcClipped_stepZero7 huv hv hC0 (sq_nonneg c) hsmall hs hdata hsub
    hp hq hrr p hpG
  have hp0 := hD0 hdp
  have hU : 0 < |p.1| := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hR : 0 < radius p := (garfExact_radius_sign hp0).2.1.mpr hlt
  have hr : 0 < r p := by linarith only [hGeo.2.2.2.2.1,hlt]
  have hrR : r p ≤ 2*radius p := by
    dsimp [radius]
    linarith only [hGeo.2.2.2.2.2,hlt]
  have hlog := riaEs_logRadius_scalar hr hR hrR hC0 (Real.rpow_nonneg (by positivity) _) hU.le
    (hp p hpG) (hq p hpG) (hrr p hpG)
  have hrd := hs.2.2.2.1.differentiableOn (by norm_num) p hdp
  have hrgD0 := ((garfExact_smooth c).1.of_le (by norm_num) : ContDiffOn ℝ 2 radius D0)
  have hrg := (hrgD0.mono hD0).differentiableOn (by norm_num) p hdp
  have eU := Model2.partialU_subset hD0 hs.2.1 hdp (hrgD0.differentiableOn (by norm_num) p hp0)
  have eV := Model2.partialV_subset hD0 hs.2.1 hdp (hrgD0.differentiableOn (by norm_num) p hp0)
  have hLU : partialU G (fun q => Real.log (r q)) p-partialU G (fun q => Real.log (radius q)) p =
      partialU G r p/r p+(1/2)/radius p := by
    rw [GT03.partialU_log (hs.2.1 p hdp) hrd hr.ne',GT03.partialU_log (hs.2.1 p hdp) hrg hR.ne',
      eU,((garfExact_radius_jet p).partials hp0).1]
    ring
  have hLV : partialV G (fun q => Real.log (r q)) p-partialV G (fun q => Real.log (radius q)) p =
      partialV G r p/r p-(1/2)/radius p := by
    rw [GT03.partialV_log (hs.2.1 p hdp) hrd hr.ne',GT03.partialV_log (hs.2.1 p hdp) hrg hR.ne',
      eV,((garfExact_radius_jet p).partials hp0).2]
    ring
  have hφG : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have eφU := Model2.partialU_subset hD0 hs.2.1 hdp (hφG.differentiableOn (by norm_num) p hp0)
  have eφV := Model2.partialV_subset hD0 hs.2.1 hdp (hφG.differentiableOn (by norm_num) p hp0)
  have hcAbs : |c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith only [hc1,sq_nonneg (c-1),sq_nonneg (c+1)]
  have hg := riaEs_background_weights hcAbs hp0
  let X := (|p.1|/|p.2|)^(c^2)
  let H := |p.1*p.2|^(-(1:ℝ)/2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hlU : |partialU G r p/r p+(1/2)/radius p| ≤ 2*C*r p*X :=
    hlog.1.trans (by
      have hh := mul_le_mul_of_nonneg_left (min_le_left (r p*X) (|p.1|))
        (show 0 ≤ 2*C by positivity)
      dsimp only [X,H] at hh ⊢
      nlinarith only [hh])
  have hlU' : |partialU G r p/r p+(1/2)/radius p| ≤ 2*C*|p.1| :=
    hlog.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hguH : |partialU D0 (phi c) p| ≤ H := hg.1.trans hg.2.2
  have h₁ := mul_le_mul hg.1 hlog.2 (abs_nonneg _) (inv_nonneg.mpr hU.le)
  have h₁H := mul_le_mul hguH hlog.2 (abs_nonneg _) hH
  have h₂ := mul_le_mul hg.2.1 hlU' (abs_nonneg _) hH
  have h₂X := mul_le_mul hg.2.1 hlU (abs_nonneg _) hH
  have hk := riaEs_kernel_algebra (d := c^2) hU (abs_pos.mpr hp0.2.ne)
  have he₁ : r p*X*H = r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
    dsimp [X,H]
    rw [abs_mul,mul_assoc,hk.1]
  have he₂ : r p*X/|p.1| = r p*(|p.1|^(c^2-1)*|p.2|^(-c^2)) := by
    dsimp [X]
    rw [mul_div_assoc,hk.2.1]
  have he₃ : |p.1| *H = Real.sqrt (|p.1|/|p.2|) := by
    dsimp [H]
    rw [abs_mul,hk.2.2]
  have hi : incomingII G r f c p ≤ 4*C*(r p*X*H)*|partialU G f p| := by
    unfold incomingII
    rw [hLV,hLU,eφU,eφV,abs_mul,abs_mul]
    have hh := mul_le_mul_of_nonneg_left (add_le_add h₁H h₂X) (abs_nonneg (partialU G f p))
    dsimp only [X,H] at hh ⊢
    nlinarith only [hh]
  have ho₁ : outgoingII1 G r f c p ≤ 2*C*(r p*X/|p.1|)*|partialV G f p| := by
    unfold outgoingII1
    rw [hLV,eφU,abs_mul,abs_mul]
    have hh := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (partialV G f p))
    rw [div_eq_mul_inv (r p*X) |p.1|]
    dsimp only [X,H] at hh ⊢
    nlinarith only [hh]
  have ho₂ : outgoingII2 G r f c p ≤ 2*C*(|p.1| *H)*|partialV G f p| := by
    unfold outgoingII2
    rw [hLU,eφV,abs_mul,abs_mul]
    have hh := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (partialV G f p))
    dsimp only [X,H] at hh ⊢
    nlinarith only [hh]
  rw [he₁] at hi
  rw [he₂] at ho₁
  rw [he₃] at ho₂
  exact ⟨by nlinarith only [hi],by nlinarith only [ho₁],by nlinarith only [ho₂]⟩

end CriticalCollapse.Ria279
