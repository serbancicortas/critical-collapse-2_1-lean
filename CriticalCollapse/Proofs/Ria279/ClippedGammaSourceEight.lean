module

public import CriticalCollapse.Proofs.Ria279.ClippedGammaAbsorbEight
public import CriticalCollapse.Proofs.Ria279.ClippedStepZeroSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L150):
the gamma bulk bound after inserting precisely the contained outgoing A1
flux, with the source geometric comparisons derived on clipped Delta. -/
theorem r63b3srcClipped_gammaSource8 {G : Set (ℝ × ℝ)} {Λ c C u v seam K δ : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hseam : u ≤ seam)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hK : 0 < K)
    (hU1 : |u| ≤ 1) (hsmall : C*|u|^2*(|u|/|v|)^(c^2) ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hD0 : G ⊆ D0)
    (hT : clippedDelta7 u v seam ⊆ G)
    (hpv : ∀ p ∈ G, 1/4 ≤ partialV G r p)
    (hp : ∀ p ∈ clippedDelta7 u v seam, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hA1 : clippedEnergy7 G (fun p => φ p-phi c p) u v seam ≤ r (u,v)*|u|^δ)
    (hboundary : K*|u|^(c^2+2) ≤ |v|) :
    (∫ t in u..v, |partialV G (fun q => Real.log (Model2.renormLapse G Ω r q)-Real.log (gamma c q)) (u,t)|) ≤
      32*((C/(c^2))*K^(-(c^2))+1+2*gammaLogConstant K)*|u|^(2-alphaC c) := by
  have hu : u < 0 := huv.trans_lt hv
  have hgeom := r63b3srcClipped_stepZero7 huv hv hC (sq_nonneg c) hsmall hs hdata hT hp hq hrr
  have hsegT (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ clippedDelta7 u v seam :=
    ⟨le_rfl,le_min ht.1 hseam,ht.2⟩
  have hroot : (u,v) ∈ clippedDelta7 u v seam := hsegT v ⟨huv,le_rfl⟩
  have hrU : r (u,v) ≤ |u| := by
    rw [abs_of_neg hu]
    linarith only [(hgeom _ hroot).2.2.2.2.2,hv,hu]
  let f := fun p => φ p-phi c p
  let E := ∫ t in u..v, (partialV G φ (u,t)-partialV D0 (phi c) (u,t))^2
  have hg : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hfv (p : ℝ × ℝ) (hpG : p ∈ G) :
      partialV G f p = partialV G φ p-partialV D0 (phi c) p := by
    rw [partialV_sub (hs.2.1 p hpG)
      (hs.2.2.2.2.1.differentiableOn (by norm_num) p hpG)
      ((hg.mono hD0).differentiableOn (by norm_num) p hpG),
      Model2.partialV_subset hD0 hs.2.1 hpG (hg.differentiableOn (by norm_num) _ (hD0 hpG))]
  have hEout : E ≤ clippedEnergy7 G f u v seam := by
    have he : E = ∫ t in u..v, (partialV G f (u,t))^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc u v := by simpa only [uIcc_of_le huv] using ht
      dsimp only
      rw [hfv (u,t) (hT (hsegT t ht'))]
    rw [he]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (le_min huv hseam) (fun _ _ => sq_nonneg _))
  have hE : E ≤ |u| * |u|^δ := (hEout.trans hA1).trans
    (mul_le_mul_of_nonneg_right hrU (Real.rpow_nonneg (abs_nonneg _) _))
  have habs : |c| ≤ 1 := by apply abs_le.mpr; constructor <;> nlinarith only [hc1,sq_nonneg (c-1),sq_nonneg (c+1)]
  have hflux := r63b3srcClipped_gammaFlux7 huv hv (by linarith : 0 < c^2) hC habs hs hdata hD0 hpv
    (fun t ht => hT (hsegT t ht))
    (fun t ht => by
      have hh := (hgeom _ (hsegT t ht)).2.2.2.2.2
      rw [abs_of_neg hu]
      have ht0 : t < 0 := ht.2.trans_lt hv
      linarith only [hh,ht0])
    (fun t ht => hp _ (hsegT t ht))
    (fun t ht => (hrr _ (hsegT t ht)).trans (by
      have hh := mul_le_mul_of_nonneg_left (min_le_left
        ((r (u,t))^3*(|u|/|t|)^(c^2)) ((r (u,t))^2*|u|)) hC
      simpa only [mul_assoc] using hh))
  have hVU : |v| ≤ |u| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [huv]
  exact hflux.trans (r63b3srcClipped_gammaAbsorb8 hc hc1 hK (abs_pos.mpr hu.ne)
    (abs_pos.mpr hv.ne) hU1 hVU hC hδ hboundary hE)

end CriticalCollapse.Ria279
