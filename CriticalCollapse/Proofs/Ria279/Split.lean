module

public import CriticalCollapse.Proofs.Ria279.Errors
public import CriticalCollapse.Proofs.Ri211.KernelAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact GarfR LocRi191 Ri211

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1158–1164): the three literal source interaction integrands have
precisely the incoming power, outgoing power, and outgoing log majorants.
Every logarithmic radius and background derivative estimate is derived. -/
theorem improveA1_source_split {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) :
    let f := fun q => φ q-phi c q
    ∀ p ∈ G, p.1 < p.2 →
      incomingII G r f c p ≤ 4*C*r p*
        (|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|partialU G f p| ∧
      outgoingII1 G r f c p ≤ 2*C*r p*
        (|p.1|^(c^2-1)*|p.2|^(-c^2))*|partialV G f p| ∧
      outgoingII2 G r f c p ≤ 2*C*Real.sqrt (|p.1|/|p.2|)*|partialV G f p| := by
  intro f p hpG hlt
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hGeo := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr p hpG
  have hD0 : G ⊆ D0 := by
    intro q hqG
    have hqR := hregion hqG
    exact ⟨hqR.2.2.1,hqR.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hqR.2.1.ne) _)))⟩
  have hp0 := hD0 hpG
  have hU : 0 < |p.1| := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hR : 0 < radius p := (garfExact_radius_sign hp0).2.1.mpr hlt
  have hr : 0 < r p := by linarith only [hGeo.2.2.2.2.1,hlt]
  have hrR : r p ≤ 2*radius p := by
    dsimp [radius]
    linarith only [hGeo.2.2.2.2.2,hlt]
  have hlog := riaEs_logRadius_scalar hr hR hrR hC0 (Real.rpow_nonneg (by positivity) _) hU.le
    (hp p hpG) (hq p hpG) (hrr p hpG)
  have hrd := hs.2.2.2.1.differentiableOn (by norm_num) p hpG
  have hrgD0 := ((garfExact_smooth c).1.of_le (by norm_num) : ContDiffOn ℝ 2 radius D0)
  have hrg := (hrgD0.mono hD0).differentiableOn (by norm_num) p hpG
  have eU := Model2.partialU_subset hD0 hs.2.1 hpG (hrgD0.differentiableOn (by norm_num) p hp0)
  have eV := Model2.partialV_subset hD0 hs.2.1 hpG (hrgD0.differentiableOn (by norm_num) p hp0)
  have hLU : partialU G (fun q => Real.log (r q)) p-partialU G (fun q => Real.log (radius q)) p =
      partialU G r p/r p+(1/2)/radius p := by
    rw [GT03.partialU_log (hs.2.1 p hpG) hrd hr.ne',GT03.partialU_log (hs.2.1 p hpG) hrg hR.ne',
      eU,((garfExact_radius_jet p).partials hp0).1]
    ring
  have hLV : partialV G (fun q => Real.log (r q)) p-partialV G (fun q => Real.log (radius q)) p =
      partialV G r p/r p-(1/2)/radius p := by
    rw [GT03.partialV_log (hs.2.1 p hpG) hrd hr.ne',GT03.partialV_log (hs.2.1 p hpG) hrg hR.ne',
      eV,((garfExact_radius_jet p).partials hp0).2]
    ring
  have hφG : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have eφU := Model2.partialU_subset hD0 hs.2.1 hpG (hφG.differentiableOn (by norm_num) p hp0)
  have eφV := Model2.partialV_subset hD0 hs.2.1 hpG (hφG.differentiableOn (by norm_num) p hp0)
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
