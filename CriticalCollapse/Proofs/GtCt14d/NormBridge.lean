module

public import CriticalCollapse.Proofs.GtCt14d.JetBounds

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b Loc4D3 _root_.CriticalCollapse.Inv

/-- The step-5 norm of a difference in: the sum of the
three exact top-order coordinate seminorms on the prescribed closed triangle. -/
noncomputable def topTripleDistance (D : Set (ℝ × ℝ)) (X Y : Triple) : ℝ :=
  fieldOrderNorm 3 D (fun q => X.1 q - Y.1 q) +
    fieldOrderNorm 2 D (fun q => X.2.1 q - Y.2.1 q) +
    fieldOrderNorm 2 D (fun q => X.2.2 q - Y.2.2 q)

/-- Graph node GT-CT-14 (proof L.360,368): a bound on all ordered jets bounds each
landed exact-order derivative. -/
theorem jetBound_fieldPartial {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {ε : ℝ} :
    ∀ {n : ℕ} {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f D → JetDist n D f (fun _ => 0) ε →
      ∀ p ∈ D, ∀ d : Fin n → Fin 2, |fieldPartial n D f p d| ≤ ε
  | 0, f, _, h, p, hp, _ => by
      change |f p| ≤ ε
      simpa only [sub_zero] using h p hp
  | n + 1, f, cf, h, p, hp, d => by
      rw [fieldPartial_succ_right hu cf hp d]
      have hd : d (Fin.last n) = 0 ∨ d (Fin.last n) = 1 := by omega
      rcases hd with hd | hd
      · rw [hd]
        exact jetBound_fieldPartial hu (pd_contDiffOn hu cf true) (h.pd_zero true) p hp (Fin.init d)
      · rw [hd]
        exact jetBound_fieldPartial hu (pd_contDiffOn hu cf false) (h.pd_zero false) p hp (Fin.init d)

/-- Graph node GT-CT-14 (proof L.360,368): max-jet distance controls the precise sum
of top-order seminorms used in the source. -/
theorem topTripleDistance_le {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {X Y : Triple} {ε : ℝ}
    (hε : 0 ≤ ε)
    (cX : ContDiffOn ℝ 3 X.1 D ∧ ContDiffOn ℝ 2 X.2.1 D ∧ ContDiffOn ℝ 2 X.2.2 D)
    (cY : ContDiffOn ℝ 3 Y.1 D ∧ ContDiffOn ℝ 2 Y.2.1 D ∧ ContDiffOn ℝ 2 Y.2.2 D)
    (h : TripleDist D X Y ε) : topTripleDistance D X Y ≤ 3 * ε := by
  have b1 := Loc4D2.fieldOrderNorm_le_of_pointwise 3 D (fun q => X.1 q - Y.1 q) ε hε
    (fun d p hp => jetBound_fieldPartial hu (cX.1.sub cY.1)
      (jetDist_sub hu cX.1 cY.1 h.1) p hp d)
  have b2 := Loc4D2.fieldOrderNorm_le_of_pointwise 2 D (fun q => X.2.1 q - Y.2.1 q) ε hε
    (fun d p hp => jetBound_fieldPartial hu (cX.2.1.sub cY.2.1)
      (jetDist_sub hu cX.2.1 cY.2.1 h.2.1) p hp d)
  have b3 := Loc4D2.fieldOrderNorm_le_of_pointwise 2 D (fun q => X.2.2 q - Y.2.2 q) ε hε
    (fun d p hp => jetBound_fieldPartial hu (cX.2.2.sub cY.2.2)
      (jetDist_sub hu cX.2.2 cY.2.2 h.2.2) p hp d)
  dsimp [topTripleDistance]
  linarith

end CriticalCollapse.GtCt14
