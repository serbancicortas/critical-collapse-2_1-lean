module

public import CriticalCollapse.Proofs.B0.Mono
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set B0 Elem

/-- Helper for Graph node GT-35: the actual
cone map H(V)=2r(u_in,V) is C4 on its closed interval, and its one-sided
endpoint derivatives are twice the frozen within-domain V derivative. -/
theorem gt35_coneRegularity {n : ℕ} {uIn V0 : ℝ} {r : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 r (b0P n uIn V0)) :
    ContDiffOn ℝ 4 (fun V => 2 * r (uIn,V)) (Icc (b0VGamma n uIn) V0) ∧
    ∀ V ∈ Icc (b0VGamma n uIn) V0,
      derivWithin (fun W => 2 * r (uIn,W)) (Icc (b0VGamma n uIn) V0) V =
        2 * partialV (b0P n uIn V0) r (uIn,V) := by
  have hmaps : MapsTo (fun V : ℝ => (uIn,V)) (Icc (b0VGamma n uIn) V0)
      (b0P n uIn V0) := fun V hV => ⟨le_rfl, huIn, hV⟩
  have hpath : ContDiffOn ℝ 4 (fun V : ℝ => (uIn,V)) (Icc (b0VGamma n uIn) V0) := by
    fun_prop
  have hlen : b0VGamma n uIn < V0 := (b0Vchart_neg huIn).trans hV0
  refine ⟨contDiffOn_const.mul (hr.comp hpath hmaps), ?_⟩
  intro V hV
  exact ((B0.hasDerivWithinAt_vslice
    (hr.differentiableOn (by norm_num) _ (hmaps hV)) hmaps).const_mul 2).derivWithin
      (uniqueDiffOn_Icc hlen _ hV)

/-- Helper for Graph node GT-35: H has a
strictly positive one-sided derivative at every exterior cone point,
including V=0, from the entire B0-EXTPOS conclusion. This does not claim
the interior inverse-coordinate or model-solution clauses of GT-35. -/
theorem gt35_exteriorCone {n : ℕ} {uIn V0 κ : ℝ} {r : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 r (regionExt uIn V0))
    (hB0_EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) :
    ContDiffOn ℝ 4 (fun V => 2 * r (uIn,V)) (Icc 0 V0) ∧
    ∀ V ∈ Icc 0 V0,
      derivWithin (fun W => 2 * r (uIn,W)) (Icc 0 V0) V =
        2 * partialV (regionExt uIn V0) r (uIn,V) ∧
      0 < derivWithin (fun W => 2 * r (uIn,W)) (Icc 0 V0) V := by
  have hmaps : MapsTo (fun V : ℝ => (uIn,V)) (Icc 0 V0) (regionExt uIn V0) :=
    fun V hV => ⟨le_rfl, huIn, hV⟩
  have hpath : ContDiffOn ℝ 4 (fun V : ℝ => (uIn,V)) (Icc 0 V0) := by fun_prop
  refine ⟨contDiffOn_const.mul (hr.comp hpath hmaps), ?_⟩
  intro V hV
  have hd := ((B0.hasDerivWithinAt_vslice
    (hr.differentiableOn (by norm_num) _ (hmaps hV)) hmaps).const_mul 2).derivWithin
      (uniqueDiffOn_Icc hV0 _ hV)
  refine ⟨hd, ?_⟩
  rw [hd]
  have hp := hB0_EXTPOS (uIn,V) (hmaps hV)
  linarith

end CriticalCollapse.MiscBGA
