module

public import CriticalCollapse.Proofs.GarfExact.Exact
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section

namespace CriticalCollapse.GarfR

open Set GarfExact DoubleNull

/-- Graph node P:garfinkle-approximation-proposition#r-gar-formula
(arXiv v1 L.1055-1058), integration tool: a continuous slice with zero derivative
in its interior has equal endpoint values, including a degenerate slice. -/
theorem rGarFormula_sliceConstant {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v))
    (hd : ∀ t ∈ Ioo u v, HasDerivAt f 0 t) : f v = f u := by
  have hle := LocPos.image_sub_le_of_hasDerivAt huv hf hd (fun _ _ => le_rfl)
  have hn : ∀ t ∈ Ioo u v, HasDerivAt (fun s => -f s) 0 t := by
    intro t ht
    convert (hd t ht).neg using 1
    norm_num
  have hge := LocPos.image_sub_le_of_hasDerivAt huv hf.neg hn (fun _ _ => le_rfl)
  simp only [Pi.neg_apply, zero_mul] at hle hge
  linarith

/-- Graph node P:garfinkle-approximation-proposition#r-gar-formula
(arXiv v1 L.1055-1058), first integration: the zero mixed derivative and outgoing
centre gauge force the outgoing radius derivative to equal one half on D0. -/
theorem rGarFormula_partialV {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r D0)
    (hw : ∀ p ∈ D0, partialU D0 (partialV D0 r) p = 0)
    (hv : ∀ t : ℝ, t < 0 → partialV D0 r (t,t) = 1/2) :
    ∀ p ∈ D0, partialV D0 r p = 1/2 := by
  intro p hp
  have hrv : ContDiffOn ℝ 1 (partialV D0 r) D0 :=
    contDiffOn_partialV (n := 1) hr garfExact_uniqueDiff
  have hmap : ∀ s ∈ Icc p.1 p.2, (s,p.2) ∈ D0 :=
    fun s hs => ⟨hs.2, hp.2⟩
  have hc := hrv.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) hmap
  have hd : ∀ s ∈ Ioo p.1 p.2,
      HasDerivAt (fun t => partialV D0 r (t,p.2)) 0 s := by
    intro s hs
    have hq := hmap s ⟨hs.1.le, hs.2.le⟩
    have hd := LocPos.hasDerivWithinAt_sliceU
      ((hrv (s,p.2) hq).differentiableWithinAt (by norm_num)) hmap
    rw [hw (s,p.2) hq] at hd
    exact hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have he := rGarFormula_sliceConstant hp.1 hc hd
  change partialV D0 r (p.2,p.2) = partialV D0 r p at he
  exact he.symm.trans (hv p.2 hp.2)

/-- Graph node P:garfinkle-approximation-proposition#r-gar-formula
(arXiv v1 L.1055-1058), second integration: the contract's wave equation and
outgoing derivative gauge determine r up to its centre value. No zero centre
value is assumed in this intermediate result. -/
theorem rGarFormula_upToCentreValue {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r D0)
    (hw : ∀ p ∈ D0, partialU D0 (partialV D0 r) p = 0)
    (hv : ∀ t : ℝ, t < 0 → partialV D0 r (t,t) = 1/2) :
    ∀ p ∈ D0, r p = r (p.1,p.1) + (p.2-p.1)/2 := by
  intro p hp
  have hmap : ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ D0 :=
    fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hp.2⟩
  have hc : ContinuousOn (fun s => r (p.1,s) - s/2) (Icc p.1 p.2) :=
    (hr.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hmap).sub
      (continuousOn_id.div_const 2)
  have hd : ∀ s ∈ Ioo p.1 p.2, HasDerivAt (fun t => r (p.1,t)-t/2) 0 s := by
    intro s hs
    have hq := hmap s ⟨hs.1.le, hs.2.le⟩
    have hd := LocPos.hasDerivWithinAt_sliceV
      ((hr (p.1,s) hq).differentiableWithinAt (by norm_num)) hmap
    rw [rGarFormula_partialV hr hw hv (p.1,s) hq] at hd
    convert (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub
      ((hasDerivAt_id s).div_const 2) using 1 <;> norm_num
    rfl
  have he := rGarFormula_sliceConstant hp.1 hc hd
  change r p - p.2/2 = r (p.1,p.1) - p.1/2 at he
  linarith

/-- Graph node P:garfinkle-approximation-proposition#r-gar-formula
(literal contract diagnostic): r=(v-u)/2+1 satisfies both listed centre
partial conditions and the zero mixed derivative, but fails the conclusion. -/
theorem rGarFormula_additiveConstantDiagnostic :
    ∃ r : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 r D0 ∧
      (∀ t : ℝ, t < 0 → partialV D0 r (t,t) = 1/2 ∧
        partialU D0 r (t,t) = -(1/2)) ∧
      (∀ p ∈ D0, partialU D0 (partialV D0 r) p = 0) ∧
      (∃ p ∈ D0, r p ≠ (p.2-p.1)/2) := by
  let r : ℝ × ℝ → ℝ := fun p => radius p + 1
  have hj (p : ℝ × ℝ) : Jet r (-(1/2)) (1/2) p := by
    simpa [r] using (garfExact_radius_jet p).add (Jet.const 1 p)
  have hv : EqOn (partialV D0 r) (fun _ => 1/2) D0 :=
    fun p hp => ((hj p).partials hp).2
  refine ⟨r, (garfExact_smooth 0).1.of_le (by norm_num) |>.add contDiffOn_const, ?_, ?_, ?_⟩
  · intro t ht
    have hp : (t,t) ∈ D0 := ⟨le_rfl, ht⟩
    exact ⟨(hv hp), ((hj (t,t)).partials hp).1⟩
  · intro p hp
    rw [partialU_congr hv hp]
    exact ((Jet.const (1/2) p).partials hp).1
  · refine ⟨(-1,-1), ⟨le_rfl, by norm_num⟩, ?_⟩
    norm_num [r, radius]

/-- Graph node P:garfinkle-approximation-proposition#r-gar-formula
(arXiv v1 L.1055-1058), exact remaining condition: under the wave equation and
the listed outgoing centre derivative, the desired radius formula is
equivalent to the zero centre trace. This adds no zero-trace premise. -/
theorem rGarFormula_characterization {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 2 r D0)
    (hw : ∀ p ∈ D0, partialU D0 (partialV D0 r) p = 0)
    (hv : ∀ t : ℝ, t < 0 → partialV D0 r (t,t) = 1/2) :
    (∀ p ∈ D0, r p = radius p) ↔ (∀ t : ℝ, t < 0 → r (t,t) = 0) := by
  constructor
  · intro he t ht
    simpa [radius] using he (t,t) ⟨le_rfl, ht⟩
  · intro hz p hp
    have he := rGarFormula_upToCentreValue hr hw hv p hp
    simpa [radius, hz p.1 (lt_of_le_of_lt hp.1 hp.2)] using he

end CriticalCollapse.GarfR
