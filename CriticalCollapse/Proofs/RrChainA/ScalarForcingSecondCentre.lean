module

public import CriticalCollapse.Proofs.RrChainA.RadiusSource
public import CriticalCollapse.Proofs.Ria279.F2CentreFive
public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ria279 Rij276 Ri211 Rrx294

/-- R63B-4 K6a, the second outgoing derivative of the scalar forcing
at the centre. The radius-weighted K5a estimate controls the one-sided
derivative on a vertical segment of the actual Region I domain. -/
theorem r63b4_scalarForcingSecondCentre {c Λ eps uIn A : ℝ} (hΛ : Λ < 0)
    (he : 0 < eps) (hce : cEps c eps ≠ 0) (hA : 0 ≤ A)
    {Ω r φ : ℝ × ℝ → ℝ} :
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let F := scalarForcing G r ce
    IsDoubleNullSolution 3 Λ G Ω r φ →
    HasCenterData G (phiCenterLog ce) Ω r φ →
    (∀ u ∈ Icc uIn a, u < vCurveEps c Λ eps u) →
    (∀ p ∈ G, |partialV G F p| ≤ A*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1)) →
    ∀ t, (t,t) ∈ G →
      |partialV G (partialV G F) (t,t)| ≤ (A/2)*|t|^(ce^2+1)*|t|^(-ce^2-2) := by
  intro a G ce F hs hd hTop hFirst t ht
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce (uEps_neg he)).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have ht0 : 0 < |t| := abs_pos.mpr (hG0 ht).2.ne
  let h := vCurveEps c Λ eps t-t
  have hh : 0 < h := sub_pos.mpr (hTop t ⟨ht.1,ht.2.1⟩)
  have hTub : ∀ s ∈ Icc 0 h, (t,t+s) ∈ G := by
    intro s hs
    exact ⟨ht.1,ht.2.1,by linarith only [hs.1],by dsimp [h] at hs; linarith only [hs.2]⟩
  let W := fun q : ℝ × ℝ => |q.1|^(ce^2)*|q.2|^(-ce^2-1)
  have hW : ContinuousWithinAt W G (t,t) := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => |q.1|^(ce^2)) (t,t) :=
      continuous_fst.continuousAt.abs.rpow_const (Or.inl ht0.ne')
    have h2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|^(-ce^2-1)) (t,t) :=
      continuous_snd.continuousAt.abs.rpow_const (Or.inl ht0.ne')
    exact (h1.mul h2).continuousWithinAt
  have hCenter := hd.2 (t,t) ht rfl
  have hr : r (t,t) = 0 := (hd.1 (t,t) ht).2.mpr rfl
  have hrv : partialV G r (t,t) = 1/2 := hCenter.1
  have hFirst₀ : partialV G F (t,t) = 0 := by
    have hh := hFirst (t,t) ht
    rw [hr,mul_zero,zero_mul,zero_mul] at hh
    exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
  have hBound (q : ℝ × ℝ) (hq : q ∈ G) : |partialV G F q| ≤ A*r q*W q := by
    simpa only [W,mul_assoc] using hFirst q hq
  have hh' := ribF2_centre_derivative hh hA (show 0 ≤ W (t,t) by dsimp [W]; positivity)
    hTub (hs.2.2.2.1.differentiableOn (by norm_num) _ ht) hW hr hFirst₀ hrv hBound
  have hEq : W (t,t) = |t|^(ce^2+1)*|t|^(-ce^2-2) := by
    dsimp only [W]
    rw [← Real.rpow_add ht0,← Real.rpow_add ht0]
    congr 1
    ring
  exact hh'.trans_eq (by rw [hEq]; ring)

end CriticalCollapse.RrChainA
