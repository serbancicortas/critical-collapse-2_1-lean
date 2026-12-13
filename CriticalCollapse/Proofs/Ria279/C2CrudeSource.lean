module

public import CriticalCollapse.Proofs.Ria279.C2CrudeScalar

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-L, scalar clauses E4(i) (C2PHI-I L275–280):
crude first derivatives under the source hypotheses, with a coefficient
depending only on |Lambda| and C0. -/
theorem c2phiL_scalar_source {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, |partialU D φ p| ≤ (1+T)/|p.1| ∧
      |partialV D φ p| ≤ (1+T)*|p.1*p.2|^(-(1:ℝ)/2) := by
  intro CG A B T D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have H := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  let f := fun q => φ q-phi c q
  intro p hpD
  have hv : p.2 < 0 := (hD0 hpD).2
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hv,abs_of_neg hpD.2.1]; linarith only [hpD.2.2.1]
  have hgeo := (H p hpD).1
  have hr0 := (hdata.1 p hpD).1
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hpD.2.1]; linarith only [hgeo.2.2.2.2.2.1,hv,hpD.2.1]
  have hsm := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hpD
  have hmC := mul_le_mul_of_nonneg_right hC
    (show 0 ≤ |p.1|^2*(|p.1|/|p.2|)^(c^2) by positivity)
  have hsmallp : |p.1|^2*(|p.1|/|p.2|)^(c^2) ≤ 1 := by nlinarith only [hmC,hsm]
  have hg := riaEs_background_weights (show |c| ≤ 1 by
    exact abs_le.mpr ⟨by nlinarith only [hc1,sq_nonneg c],by nlinarith only [hc1,sq_nonneg c]⟩) (hD0 hpD)
  have egU := Model2.partialU_subset hD0 hs.2.1 hpD
    (hG0.2.2.2.2.1.differentiableOn (by norm_num) p (hD0 hpD))
  have egV := Model2.partialV_subset hD0 hs.2.1 hpD
    (hG0.2.2.2.2.1.differentiableOn (by norm_num) p (hD0 hpD))
  have heU := partialU_sub (hs.2.1 p hpD)
    (hs.2.2.2.2.1.differentiableOn (by norm_num) p hpD)
    (hG.2.2.2.2.1.differentiableOn (by norm_num) p hpD)
  have heV := partialV_sub (hs.2.1 p hpD)
    (hs.2.2.2.2.1.differentiableOn (by norm_num) p hpD)
    (hG.2.2.2.2.1.differentiableOn (by norm_num) p hpD)
  have hb := (H p hpD).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hT)
  change |partialU D f p| ≤ T*(r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) at hb
  have hb' : |partialU D f p| ≤ T*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2| := by convert hb using 1; ring
  have hgv : |partialV D (phi c) p| ≤ (|p.1| *|p.2|)^(-(1:ℝ)/2) := by rw [egV,← abs_mul]; exact hg.2.1
  have hh := c2phiL_scalar_algebra (a := partialV D f p) (b := partialU D f p)
    (gu := partialU D (phi c) p) (gv := partialV D (phi c) p) (abs_pos.mpr hv.ne) hVU hr0 hRU hT hsmallp
    (H p hpD).2.2.2.2.2.1 hb' (by simpa only [egU] using hg.1) hgv
  change partialU D f p = _ at heU
  change partialV D f p = _ at heV
  rw [heU,heV,sub_add_cancel,sub_add_cancel] at hh
  rw [← abs_mul] at hh
  exact hh

end CriticalCollapse.Ria279
