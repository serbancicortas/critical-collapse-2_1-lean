module

public import CriticalCollapse.Proofs.Core239.Constants

@[expose] public section
namespace CriticalCollapse.Core239
open Set Loc4 GtCt14 Loc4b

/-- The time translation between centre vertices in the (ρ,t) chart,
 and L.625; ρ is unchanged. -/
def timeShift (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, s + p.2)

/-- Pullback of a source field by the vertex translation,. -/
def shiftField (s : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (timeShift s p)

/-- The three source fields after the same vertex translation,
 and L.625. -/
def shiftTriple (s : ℝ) (X : Triple) : Triple :=
  (shiftField s X.1, shiftField s X.2.1, shiftField s X.2.2)

/-- Graph node CTX-VC, arbitrary vertex:
the vertex translation maps the complete closed centre triangle. -/
theorem timeShift_maps (t₀ s δ : ℝ) :
    MapsTo (timeShift s) (deltaJ (t₀ - s) δ) (deltaJ t₀ δ) := by
  intro p hp
  rcases hp with ⟨ha, hb, hc, hd⟩
  change 0 ≤ p.1 ∧ p.1 ≤ δ / 2 ∧ t₀ + p.1 ≤ s + p.2 ∧ s + p.2 ≤ t₀ + δ - p.1
  exact ⟨ha, hb, by linarith, by linarith⟩

/-- Graph node CTX-VC, arbitrary vertex:
classical within-domain regularity pulls back by the vertex translation. -/
theorem contDiffOn_shift {t₀ s δ : ℝ} {n : WithTop ℕ∞} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (deltaJ t₀ δ)) :
    ContDiffOn ℝ n (shiftField s f) (deltaJ (t₀ - s) δ) :=
  hf.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
    (timeShift_maps t₀ s δ)

/-- Graph node CTX-VC, arbitrary vertex:
the within derivative commutes with the affine vertex translation. -/
theorem fderivWithin_shift {t₀ s δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (deltaJ t₀ δ)) {p : ℝ × ℝ} (hp : p ∈ deltaJ (t₀ - s) δ) :
    fderivWithin ℝ (shiftField s f) (deltaJ (t₀ - s) δ) p =
      fderivWithin ℝ f (deltaJ t₀ δ) (timeShift s p) := by
  have hs : HasFDerivAt (timeShift s) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
    convert (hasFDerivAt_id p).const_add ((0, s) : ℝ × ℝ) using 1
    ext q <;> simp [timeShift]
  have hh := ((hf _ (timeShift_maps t₀ s δ hp)).hasFDerivWithinAt.comp p
    hs.hasFDerivWithinAt (timeShift_maps t₀ s δ)).fderivWithin
      ((uniqueDiffOn_deltaJ (t₀ - s) hδ) p hp)
  simpa only [ContinuousLinearMap.comp_id, shiftField, Function.comp_def] using! hh

/-- Graph node CTX-VC, arbitrary vertex:
the radial partial commutes with translation of the centre vertex. -/
theorem partialU_shift {t₀ s δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (deltaJ t₀ δ)) :
    EqOn (partialU (deltaJ (t₀ - s) δ) (shiftField s f))
      (shiftField s (partialU (deltaJ t₀ δ) f)) (deltaJ (t₀ - s) δ) := by
  intro p hp
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (fderivWithin_shift hδ hf hp)

/-- Graph node CTX-VC, arbitrary vertex:
the time partial commutes with translation of the centre vertex. -/
theorem partialV_shift {t₀ s δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (deltaJ t₀ δ)) :
    EqOn (partialV (deltaJ (t₀ - s) δ) (shiftField s f))
      (shiftField s (partialV (deltaJ t₀ δ) f)) (deltaJ (t₀ - s) δ) := by
  intro p hp
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (fderivWithin_shift hδ hf hp)

/-- Graph node CTX-VC, arbitrary vertex:
the second radial partial commutes with the vertex translation. -/
theorem partialUU_shift {t₀ s δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ)) :
    EqOn (partialU (deltaJ (t₀ - s) δ) (partialU (deltaJ (t₀ - s) δ) (shiftField s f)))
      (shiftField s (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) f))) (deltaJ (t₀ - s) δ) := by
  intro p hp
  rw [Calc.partialU_congr (partialU_shift hδ (hf.differentiableOn two_ne_zero)) hp]
  exact partialU_shift hδ ((Calc.contDiffOn_partialU (uniqueDiffOn_deltaJ t₀ hδ) hf).differentiableOn one_ne_zero) hp

/-- Graph node CTX-VC, arbitrary vertex:
the second time partial commutes with the vertex translation. -/
theorem partialVV_shift {t₀ s δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ)) :
    EqOn (partialV (deltaJ (t₀ - s) δ) (partialV (deltaJ (t₀ - s) δ) (shiftField s f)))
      (shiftField s (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) f))) (deltaJ (t₀ - s) δ) := by
  intro p hp
  rw [Calc.partialV_congr (partialV_shift hδ (hf.differentiableOn two_ne_zero)) hp]
  exact partialV_shift hδ ((Calc.contDiffOn_partialV (uniqueDiffOn_deltaJ t₀ hδ) hf).differentiableOn one_ne_zero) hp

/-- Graph node CTX-VC, arbitrary vertex:
the entire source solution class is preserved by translation,
including the centre data and all closed-domain equations. -/
theorem classUJ_shift {Λ t₀ s δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F t₀ δ) :
    shiftTriple s X ∈ classUJ Λ (fun t => F (s + t)) (t₀ - s) δ := by
  have hr2 := hX.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hr := hr2.differentiableOn two_ne_zero
  have hw := hX.2.1.differentiableOn two_ne_zero
  have hf := hX.2.2.1.differentiableOn two_ne_zero
  refine ⟨contDiffOn_shift hX.1, contDiffOn_shift hX.2.1, contDiffOn_shift hX.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hX.2.2.2.1 (timeShift s p) ⟨timeShift_maps t₀ s δ hp.1, hp.2⟩
  · intro p hp
    have he := hX.2.2.2.2.1 (timeShift s p) ⟨timeShift_maps t₀ s δ hp.1, hp.2⟩
    dsimp only [shiftTriple]
    change _ - _ + _ / _ * _ = _ / _ * _
    rw [partialUU_shift hδ hX.2.2.1 hp.1, partialVV_shift hδ hX.2.2.1 hp.1,
      partialU_shift hδ hr hp.1, partialU_shift hδ hf hp.1,
      partialV_shift hδ hr hp.1, partialV_shift hδ hf hp.1]
    exact he
  · intro p hp
    have he := hX.2.2.2.2.2.1 (timeShift s p) (timeShift_maps t₀ s δ hp)
    dsimp only [shiftTriple]
    change _ - _ = _
    rw [partialUU_shift hδ hr2 hp, partialVV_shift hδ hr2 hp]
    exact he
  · intro p hp
    have he := hX.2.2.2.2.2.2.1 (timeShift s p) (timeShift_maps t₀ s δ hp)
    dsimp only [shiftTriple]
    change _ - _ = _
    rw [partialUU_shift hδ hX.2.1 hp, partialVV_shift hδ hX.2.1 hp,
      partialV_shift hδ hf hp, partialU_shift hδ hf hp]
    exact he
  · intro p hp
    have hc := hX.2.2.2.2.2.2.2 (timeShift s p) ⟨timeShift_maps t₀ s δ hp.1, hp.2⟩
    dsimp only [shiftTriple]
    change shiftField s X.1 p = 0 ∧ _ = 1 ∧ shiftField s X.2.1 p = 0 ∧ _ = 0 ∧
      shiftField s X.2.2 p = F (s + p.2) ∧ _ = 0
    rw [partialU_shift hδ hr hp.1, partialU_shift hδ hw hp.1, partialU_shift hδ hf hp.1]
    exact hc

end CriticalCollapse.Core239
