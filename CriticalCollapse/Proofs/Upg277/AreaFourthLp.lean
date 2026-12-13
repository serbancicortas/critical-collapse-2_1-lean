module

public import CriticalCollapse.Proofs.Upg277.AreaLpTransport

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory
open scoped ENNReal

/-- Graph node H4-AREA: continuous lower-order coordinate terms on a fixed compact interval
belong to every Lp, without any epsilon-uniform bound assertion. -/
theorem h4Area_memLp_of_continuousOn {a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f p (volume.restrict (Icc a b)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply (memLp_const (μ := volume.restrict (Icc a b)) (p := p) |C|).of_le
    (hf.aestronglyMeasurable measurableSet_Icc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  simpa only [Real.norm_eq_abs,abs_abs] using (hC x hx).trans (le_abs_self C)

/-- Graph node H4-AREA,: the fourth composition chain
has the physical fourth jet's sharp Lp range. Every other term is
continuous by the matched C3 scalar and the C4 positive radius chart. -/
theorem h4Area_fourthChain_memLp {a b c d p : ℝ} {f g F4 : ℝ → ℝ}
    (hab : a < b) (hcd : c < d) (hp : 0 < p)
    (hf : ContDiffOn ℝ 3 f (Icc c d)) (hg : ContDiffOn ℝ 4 g (Icc a b))
    (hm : MapsTo g (Icc a b) (Icc c d))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin g (Icc a b) x)
    (hF1 : IntegrableOn F4 (Icc (g a) (g b)))
    (hFp : MemLp F4 (ENNReal.ofReal p) (volume.restrict (Icc (g a) (g b)))) :
    MemLp (fun x => F4 (g x)*(derivWithin g (Icc a b) x)^4+
      6*iteratedDerivWithin 3 f (Icc c d) (g x)*(derivWithin g (Icc a b) x)^2*iteratedDerivWithin 2 g (Icc a b) x+
      3*iteratedDerivWithin 2 f (Icc c d) (g x)*(iteratedDerivWithin 2 g (Icc a b) x)^2+
      4*iteratedDerivWithin 2 f (Icc c d) (g x)*derivWithin g (Icc a b) x*iteratedDerivWithin 3 g (Icc a b) x+
      derivWithin f (Icc c d) (g x)*iteratedDerivWithin 4 g (Icc a b) x)
      (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  let I := Icc a b
  let J := Icc c d
  have hI := uniqueDiffOn_Icc hab
  have hJ := uniqueDiffOn_Icc hcd
  have f1 : ContinuousOn (derivWithin f J ∘ g) I :=
    (hf.derivWithin hJ (show (0:WithTop ℕ∞)+1 ≤ 3 by norm_num)).continuousOn.comp hg.continuousOn hm
  have f2 : ContinuousOn (iteratedDerivWithin 2 f J ∘ g) I :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) hJ).comp hg.continuousOn hm
  have f3 : ContinuousOn (iteratedDerivWithin 3 f J ∘ g) I :=
    (hf.continuousOn_iteratedDerivWithin (by norm_num) hJ).comp hg.continuousOn hm
  have g1 : ContinuousOn (derivWithin g I) I :=
    (hg.derivWithin hI (show (0:WithTop ℕ∞)+1 ≤ 4 by norm_num)).continuousOn
  have g2 : ContinuousOn (iteratedDerivWithin 2 g I) I := hg.continuousOn_iteratedDerivWithin (by norm_num) hI
  have g3 : ContinuousOn (iteratedDerivWithin 3 g I) I := hg.continuousOn_iteratedDerivWithin (by norm_num) hI
  have g4 : ContinuousOn (iteratedDerivWithin 4 g I) I := hg.continuousOn_iteratedDerivWithin (by norm_num) hI
  have hmain := h4Area_memLp_comp_of_pos_deriv hab (hg.of_le (by norm_num)) hpos hp hF1 hFp
  have hcoef : MemLp (fun x => (derivWithin g I x)^4) ⊤ (volume.restrict I) :=
    h4Area_memLp_of_continuousOn (g1.pow 4)
  have ht1 : MemLp (fun x => F4 (g x)*(derivWithin g I x)^4) (ENNReal.ofReal p) (volume.restrict I) :=
    hmain.mul hcoef
  have ht2 := h4Area_memLp_of_continuousOn (p := ENNReal.ofReal p) ((((continuousOn_const (c := (6:ℝ))).mul f3).mul (g1.pow 2)).mul g2)
  have ht3 := h4Area_memLp_of_continuousOn (p := ENNReal.ofReal p) (((continuousOn_const (c := (3:ℝ))).mul f2).mul (g2.pow 2))
  have ht4 := h4Area_memLp_of_continuousOn (p := ENNReal.ofReal p) ((((continuousOn_const (c := (4:ℝ))).mul f2).mul g1).mul g3)
  have ht5 := h4Area_memLp_of_continuousOn (p := ENNReal.ofReal p) (f1.mul g4)
  exact (((ht1.add ht2).add ht3).add ht4).add ht5

end CriticalCollapse.Upg277
