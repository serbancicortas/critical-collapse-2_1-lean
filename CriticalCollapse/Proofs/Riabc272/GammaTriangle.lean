module

public import CriticalCollapse.Proofs.Riabc272.GammaFlux
public import CriticalCollapse.Proofs.Riabc272.GammaRemainder
public import CriticalCollapse.Proofs.Riabc272.Energy

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set MeasureTheory CentreExt DoubleNull GarfExact Ri211

/-- Graph node RIA-BC, logarithmic improvement on one centre triangle
: the proved preliminary radius and H-r bounds,
together with RIA-ES, give the exact C_gamma estimate. The outgoing flux
is compared to the energy with all derivative domains reconciled. -/
theorem riaBc_gamma_triangle {Λ c K u v : ℝ} (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huv : u < v) (hv : v < 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle u v) Ω r φ)
    (hdata : HasCenterData (centreTriangle u v) (phiCenterLog c) Ω r φ)
    (hcut : |u| ≤ bootstrapThreshold Λ (c^2) K)
    (hbound : K*|u|^(c^2+2) ≤ |v|)
    (hrv : ∀ p ∈ centreTriangle u v, 1/4 ≤ partialV (centreTriangle u v) r p)
    (hru : ∀ p ∈ centreTriangle u v, r p ≤ 3*(p.2-p.1)/4)
    (hp : ∀ p ∈ centreTriangle u v, |partialV (centreTriangle u v) r p-1/2| ≤
      radiusConstant Λ (c^2)*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hrr : ∀ p ∈ centreTriangle u v, |r p-radius p| ≤
      radiusConstant Λ (c^2)*(r p)^3*(|p.1|/|p.2|)^(c^2))
    (henergy : energy (centreTriangle u v) (fun p => φ p-phi c p) (u,v) ≤
      energyConstant Λ (c^2) K*(r (u,v)*|u|^(2*((1-c^2)*(3+2*c^2)/2)))) :
    |Real.log (Ω (u,v)/partialV (centreTriangle u v) r (u,v))-Real.log (gamma c (u,v))| ≤
      gammaConstant Λ (c^2) K*|u|^(2-c^2*(c^2+1)) := by
  let T := centreTriangle u v
  let f := fun p => φ p-phi c p
  let E := ∫ t in u..v, (partialV T φ (u,t)-partialV D0 (phi c) (u,t))^2
  have hu : u < 0 := huv.trans hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hD0 : T ⊆ D0 := fun p hp => ⟨hp.2.1,hp.2.2.trans_lt hv⟩
  have hseg : ∀ t ∈ Icc u v, (u,t) ∈ T := fun t ht => ⟨le_rfl,ht.1,ht.2⟩
  have hg : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hfv (p : ℝ × ℝ) (hpT : p ∈ T) :
      partialV T f p = partialV T φ p-partialV D0 (phi c) p := by
    rw [partialV_sub (hs.2.1 p hpT)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) p hpT)
      ((hg.mono hD0).differentiableOn (by norm_num) p hpT),
      Model2.partialV_subset hD0 hs.2.1 hpT (hg.differentiableOn (by norm_num) _ (hD0 hpT))]
  have hEout : E ≤ energy T f (u,v) := by
    have he : E = ∫ t in u..v, (partialV T f (u,t))^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc u v := by simpa only [uIcc_of_le huv.le] using ht
      dsimp only
      rw [hfv (u,t) (hseg t ht')]
    rw [he]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg huv.le (fun _ _ => sq_nonneg _))
  have hrU : r (u,v) ≤ |u| := by
    have hh := hru (u,v) ⟨le_rfl,huv.le,le_rfl⟩
    rw [abs_of_neg hu]
    linarith
  have hB : 0 ≤ energyConstant Λ (c^2) K := (riaBc_constants_positive hK).2.1.le
  have hEbound : E ≤ energyConstant Λ (c^2) K*|u|^(1+2*((1-c^2)*(3+2*c^2)/2)) := by
    apply (hEout.trans henergy).trans
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hrU (Real.rpow_nonneg hU.le (2*((1-c^2)*(3+2*c^2)/2)))) hB
    rw [Real.rpow_add hU,Real.rpow_one]
    exact hh
  have habs : |c| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hflux := riaBc_gamma_flux huv.le hv (by linarith : 0 < c^2)
    (show 0 ≤ radiusConstant Λ (c^2) by unfold radiusConstant; positivity) habs hs hdata hD0 hrv hseg
    (fun t ht => by
      have hh := hru (u,t) (hseg t ht)
      rw [abs_of_neg hu]
      have ht0 : t < 0 := ht.2.trans_lt hv
      linarith)
    (fun t ht => hp (u,t) (hseg t ht)) (fun t ht => hrr (u,t) (hseg t ht))
  have hVU : |v| ≤ |u| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith
  exact hflux.trans (riaBc_gamma_remainder hΛ hc hc1 hK hU hV hVU hbound hcut hEbound)

end CriticalCollapse.Riabc272
