module

public import CriticalCollapse.Proofs.Cxt273.Cover

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b CextO3 ZClass
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative cover algebra
(619–622): the scalar's gluing coefficient six
and the geometry's coefficient three give a common coefficient six
on the sum of the three actual tracked quantities. -/
theorem c3Upg_cover_sum_le {p r w p0 r0 w0 p1 r1 w1 p2 r2 w2 : ℝ≥0∞}
    (hp : p ≤ 6*max p0 (max p1 p2))
    (hr : r ≤ 3*max r0 (max r1 r2))
    (hw : w ≤ 3*max w0 (max w1 w2)) :
    p+r+w ≤ 6*((p0+r0+w0)+(p1+r1+w1)+(p2+r2+w2)) := by
  have hm (a b c : ℝ≥0∞) : max a (max b c) ≤ a+b+c :=
    max_le (le_self_add.trans le_self_add) (max_le (le_add_self.trans le_self_add) le_add_self)
  have hg (a b c : ℝ≥0∞) : 3*max a (max b c) ≤ 6*(a+b+c) := by
    exact (mul_le_mul_of_nonneg_left (hm a b c) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ≥0∞) ≤ 6) (by positivity))
  calc p+r+w ≤ 6*(p0+p1+p2)+6*(r0+r1+r2)+6*(w0+w1+w2) :=
      add_le_add (add_le_add (hp.trans (mul_le_mul_of_nonneg_left (hm _ _ _) (by positivity)))
        (hr.trans (hg _ _ _))) (hw.trans (hg _ _ _))
    _ = _ := by ring

/-- Graph node C3-UPG#cover and C3-UPG(iv)
(619–622): the full actual rho-t tracked sum on
the next triangle is bounded by six times the old, capped far and
restart sums. These are exactly the source cover pieces and
within-domain derivatives; no abstract cover or cap is assumed. -/
theorem c3Upg_tracked_cover_le {a τ eta l0 α : ℝ} {φ r ω : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (ha : τ < a) (hη : 0 < eta) (hstep : eta=l0/4) (hητ : eta ≤ τ)
    (hOld : ContDiffOn ℝ 3 φ (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧ ContDiffOn ℝ 3 ω (centreTriangle 0 τ))
    (hFar : ContDiffOn ℝ 3 φ (c3RestartFarCap a τ eta l0) ∧
      ContDiffOn ℝ 4 r (c3RestartFarCap a τ eta l0) ∧ ContDiffOn ℝ 3 ω (c3RestartFarCap a τ eta l0))
    (hRestart : ContDiffOn ℝ 3 φ (centreTriangle (τ-eta) (min a (τ+3*l0/4))) ∧
      ContDiffOn ℝ 4 r (centreTriangle (τ-eta) (min a (τ+3*l0/4))) ∧
      ContDiffOn ℝ 3 ω (centreTriangle (τ-eta) (min a (τ+3*l0/4)))) :
    let A := rhoTDomain (centreTriangle 0 τ)
    let B := rhoTDomain (c3RestartFarCap a τ eta l0)
    let C := rhoTDomain (centreTriangle (τ-eta) (min a (τ+3*l0/4)))
    let K := rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4)))
    c3xWeightedDerivativeSize 3 α K (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) K (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) K (pullbackRhoT ω) ≤
      6*((c3xWeightedDerivativeSize 3 α A (pullbackRhoT φ)+
          c3xHolderDerivativeSize 4 (α-1/2) A (pullbackRhoT r)+c3xHolderDerivativeSize 3 (α-1/2) A (pullbackRhoT ω))+
        (c3xWeightedDerivativeSize 3 α B (pullbackRhoT φ)+
          c3xHolderDerivativeSize 4 (α-1/2) B (pullbackRhoT r)+c3xHolderDerivativeSize 3 (α-1/2) B (pullbackRhoT ω))+
        (c3xWeightedDerivativeSize 3 α C (pullbackRhoT φ)+
          c3xHolderDerivativeSize 4 (α-1/2) C (pullbackRhoT r)+c3xHolderDerivativeSize 3 (α-1/2) C (pullbackRhoT ω))) := by
  dsimp only
  have hβ : 0 ≤ α-1/2 := by linarith
  have hp := Cxt273.c3Upg_cover_sizes hα hβ ha hη hstep hητ hOld.1 hFar.1 hRestart.1
  have hr := Cxt273.c3Upg_cover_sizes hα hβ ha hη hstep hητ hOld.2.1 hFar.2.1 hRestart.2.1
  have hw := Cxt273.c3Upg_cover_sizes hα hβ ha hη hstep hητ hOld.2.2 hFar.2.2 hRestart.2.2
  exact c3Upg_cover_sum_le hp.2.1 hr.2.2 hw.2.2

end CriticalCollapse.Upg277
