module

public import CriticalCollapse.Proofs.Ria279.LapseCommute
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology MeasureTheory DoubleNull

/-- Graph node RIB-LAPSE2, differentiation in (2.2.1)
(RI-GAPS-B L173–179): differentiation under a fixed null integral
inside a contained rectangle, with regularity only on the domain. -/
theorem ribLapse2_rectangle_integral_derivative {D : Set (ℝ × ℝ)}
    {Q : ℝ × ℝ → ℝ} {a b c d t : ℝ} (hab : a ≤ b) (hct : c < t) (htd : t < d)
    (hD : UniqueDiffOn ℝ D) (hQ : ContDiffOn ℝ 1 Q D)
    (hrect : Icc a b ×ˢ Icc c d ⊆ D) :
    HasDerivAt (fun x => ∫ s in a..b, Q (s,x))
      (∫ s in a..b, partialV D Q (s,t)) t := by
  let k := fun s => max a (min b s)
  have hk (s : ℝ) : k s ∈ Icc a b := by
    dsimp only [k]
    exact ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩
  have ck : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hvc := (contDiffOn_partialV (n := 0) hQ hD).continuousOn
  have sec {G : ℝ × ℝ → ℝ} (hc : ContinuousOn G D) (x : ℝ) (hx : x ∈ Icc c d) :
      Continuous (fun s => G (k s,x)) :=
    hc.comp_continuous (ck.prodMk continuous_const) (fun s => hrect ⟨hk s,hx⟩)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hvc.mono hrect)
  have hd (x : ℝ) (hx : x ∈ Ioo c d) (s : ℝ) :
      HasDerivAt (fun y => Q (k s,y)) (partialV D Q (k s,x)) x := by
    have hl : HasDerivWithinAt (fun y : ℝ => (k s,y)) ((0:ℝ),1) (Icc c d) x :=
      (hasDerivWithinAt_const x _ (k s)).prodMk (hasDerivWithinAt_id x _)
    have hh := (hQ.differentiableOn (by norm_num) _ (hrect ⟨hk s,⟨hx.1.le,hx.2.le⟩⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt
      x hl (fun y hy => hrect ⟨hk s,hy⟩)
    exact hh.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b)
    (F := fun x s => Q (k s,x)) (F' := fun x s => partialV D Q (k s,x))
    (s := Ioo c d) (x₀ := t) (bound := fun _ => M)
    (Ioo_mem_nhds hct htd)
    (by filter_upwards [Ioo_mem_nhds hct htd] with x hx
        exact (sec hQ.continuousOn x ⟨hx.1.le,hx.2.le⟩).aestronglyMeasurable)
    ((sec hQ.continuousOn t ⟨hct.le,htd.le⟩).intervalIntegrable _ _)
    ((sec hvc t ⟨hct.le,htd.le⟩).aestronglyMeasurable)
    (Eventually.of_forall fun s _ x hx => hM (k s,x) ⟨hk s,⟨hx.1.le,hx.2.le⟩⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ x hx => hd x hx s)
  have eq (G : ℝ × ℝ → ℝ) (x : ℝ) :
      (∫ s in a..b, G (k s,x)) = ∫ s in a..b, G (s,x) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    have he : k s = s := by dsimp only [k]; rw [min_eq_right hs.2,max_eq_right hs.1]
    change G (k s,x) = G (s,x)
    rw [he]
  have he : (fun x => ∫ s in a..b, Q (k s,x)) = (fun x => ∫ s in a..b, Q (s,x)) := funext (eq Q)
  rw [he,eq (partialV D Q) t] at hh
  exact hh.2

end CriticalCollapse.Ria279
