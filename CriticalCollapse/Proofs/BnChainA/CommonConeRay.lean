module

public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.Eps290.RaychaudhuriChange

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Eps290

/-- Graph node BND-O1, outgoing constraint in the common chart
.
The original positive lapse and outgoing Raychaudhuri data transform
to the actual BNC-01 interval, preserving the radius slope and the
constraint at every point including the endpoints. -/
theorem bndO1_common_cone_ray {n : ℕ} (hn : 1 ≤ n) {vStar a b : ℝ}
    (hvStar : vStar < 0) (hab : a < b) {r Ω φ : ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (Icc a b))
    (hΩ : ContDiffOn ℝ 3 Ω (Icc a b))
    (hφ : ContDiffOn ℝ 3 φ (Icc a b))
    (hΩpos : ∀ V ∈ Icc a b, 0 < Ω V)
    (hSlope : ∀ V ∈ Icc a b, 0 < derivWithin r (Icc a b) V)
    (hRay : ∀ V ∈ Icc a b,
      derivWithin (fun V => Real.log (Ω V)) (Icc a b) V * derivWithin r (Icc a b) V =
        derivWithin (derivWithin r (Icc a b)) (Icc a b) V +
          r V * (derivWithin φ (Icc a b) V)^2) :
    let H := bnc01CommonCoordinate n vStar
    let T := Icc a b
    let S := Icc (H a) (H b)
    let G := Function.invFunOn H T
    let rc := r ∘ G
    let pc := φ ∘ G
    let wc := fun ξ => Real.log (derivWithin G S ξ * Ω (G ξ))
    ContDiffOn ℝ 4 rc S ∧ ContDiffOn ℝ 3 pc S ∧ ContDiffOn ℝ 3 wc S ∧
    (∀ ξ ∈ S, 0 < derivWithin rc S ξ) ∧
    ∀ ξ ∈ S, derivWithin wc S ξ * derivWithin rc S ξ =
      derivWithin (derivWithin rc S) S ξ + rc ξ * (derivWithin pc S ξ)^2 := by
  intro H T S G rc pc wc
  obtain ⟨d,_,_,_⟩ := bnc01_common_compact_charts hn hvStar hab
  have hS : UniqueDiffOn ℝ S := d.symm.uniqueDiffOn
  have hT : UniqueDiffOn ℝ T := d.uniqueDiffOn
  have hG : ContDiffOn ℝ 4 G S := d.contDiffOn_inv
  have hg : DifferentiableOn ℝ G S := hG.differentiableOn (by norm_num)
  have hJ : ContDiffOn ℝ 3 (derivWithin G S) S := hG.derivWithin hS (by norm_num)
  have hJpos (ξ : ℝ) (hξ : ξ ∈ S) : 0 < derivWithin G S ξ :=
    d.symm.derivWithin_pos (by norm_num) hξ
  have hOlog : ContDiffOn ℝ 3 (fun V => Real.log (Ω V)) T :=
    hΩ.log (fun V hV => (hΩpos V hV).ne')
  have hwC : ContDiffOn ℝ 3 wc S :=
    (hJ.mul (hΩ.comp (hG.of_le (by norm_num)) d.mapsTo_inv)).log
      (fun ξ hξ => (mul_pos (hJpos ξ hξ) (hΩpos _ (d.mapsTo_inv hξ))).ne')
  have hrc : ContDiffOn ℝ 4 rc S := hr.comp hG d.mapsTo_inv
  have hpc : ContDiffOn ℝ 3 pc S := hφ.comp (hG.of_le (by norm_num)) d.mapsTo_inv
  have slope (ξ : ℝ) (hξ : ξ ∈ S) : 0 < derivWithin rc S ξ := by
    have hd := ((hr.differentiableOn (by norm_num) (G ξ) (d.mapsTo_inv hξ)).hasDerivWithinAt.comp
      ξ (hg ξ hξ).hasDerivWithinAt d.mapsTo_inv).derivWithin (hS ξ hξ)
    rw [show derivWithin rc S ξ = _ from hd]
    exact mul_pos (hSlope _ (d.mapsTo_inv hξ)) (hJpos ξ hξ)
  refine ⟨hrc,hpc,hwC,slope,?_⟩
  have hCov := raychaudhuriCoefficient_change hS hT (0:ℝ)
    (hr.of_le (by norm_num)) (hφ.of_le (by norm_num)) (hG.of_le (by norm_num))
    d.mapsTo_inv (fun ξ hξ => (hSlope _ (d.mapsTo_inv hξ)).ne')
    (fun ξ hξ => (hJpos ξ hξ).ne')
  intro ξ hξ
  have hGp := d.mapsTo_inv hξ
  have hOld' : derivWithin (fun V => Real.log (Ω V)) T (G ξ) =
      raychaudhuriCoefficient T 0 r φ (G ξ) := by
    simpa [raychaudhuriCoefficient] using (eq_div_iff (hSlope _ hGp).ne').mpr (hRay _ hGp)
  have hLogJ := (((hJ.differentiableOn (by norm_num)) ξ hξ).hasDerivWithinAt).log
    (hJpos ξ hξ).ne'
  have hLogΩ := ((hOlog.differentiableOn (by norm_num) _ hGp).hasDerivWithinAt.comp
    ξ (hg ξ hξ).hasDerivWithinAt d.mapsTo_inv)
  have hLogCov (y : ℝ) (hy : y ∈ S) :
      wc y = Real.log (derivWithin G S y) + Real.log (Ω (G y)) :=
    Real.log_mul (hJpos y hy).ne' (hΩpos _ (d.mapsTo_inv hy)).ne'
  have hLog := ((hLogJ.add hLogΩ).congr (fun y hy => hLogCov y hy)
    (hLogCov ξ hξ)).derivWithin (hS ξ hξ)
  have hEq : derivWithin wc S ξ = raychaudhuriCoefficient S 0 rc pc ξ := by
    rw [hLog,hCov ξ hξ,hOld']
    ring
  simpa [raychaudhuriCoefficient, sq] using (eq_div_iff (slope ξ hξ).ne').mp hEq

end CriticalCollapse.BnChainA
