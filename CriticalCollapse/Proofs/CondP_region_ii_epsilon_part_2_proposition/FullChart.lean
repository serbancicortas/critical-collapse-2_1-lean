module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.RrChainD.GChartSolution
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 DoubleNull GammaCe RrChainD Rrx294

set_option autoImplicit false

/-- The corrected frozen integral is the chart used by the strip estimates. -/
theorem regionIIEpsilonPart2_fullChart {n : ℕ} {c uIn V₀ t ε : ℝ}
    {Ω r : ℝ × ℝ → ℝ} :
    tildeVMap (b0P n uIn V₀) c t ε Ω r =
      tildeV ε (c ^ 2) |t| (fun V => Gt36.bondiGamma (b0P n uIn V₀) Ω r (t, V)) :=
  rfl

/-- The frozen seam calls for a two-sided derivative. The full background
contains a neighbourhood of the negative seam on the terminal cone. -/
theorem regionIIEpsilonPart2_fullChart_hasDerivAt {n : ℕ} {c Λ uIn V₀ t ε V : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ)
    (ht : t ∈ Ico uIn 0) (hV₀ : 0 < V₀)
    (hV : V ∈ Ioo (b0VGamma n t) 0)
    (hε : 0 ≤ ε * (2 - ε))
    (hr : ∀ z ∈ Ioo (b0VGamma n t) V₀, 0 < partialV (b0P n uIn V₀) r (t, z)) :
    HasDerivAt (tildeVMap (b0P n uIn V₀) c t ε Ω r)
      ((2 * |t| ^ (c ^ 2) / (Ω (t,V) / partialV (b0P n uIn V₀) r (t,V))) ^
        (ε * (2 - ε))) V := by
  let P := b0P n uIn V₀
  let J := Ioo (b0VGamma n t) V₀
  let F : ℝ → ℝ := fun z =>
    (2 * |t| ^ (c ^ 2) / (Ω (t,z) / partialV P r (t,z))) ^ (ε * (2 - ε))
  have hMaps : MapsTo (fun z : ℝ => (t,z)) J P :=
    fun z hz => ⟨ht.1, ht.2, hz.1.le, hz.2.le⟩
  have hΩc := hSol.2.2.1.continuousOn.comp (by fun_prop : ContinuousOn (fun z : ℝ => (t,z)) J) hMaps
  have hRc := (contDiffOn_partialV (n := 3) hSol.2.2.2.1 hSol.2.1).continuousOn.comp
    (by fun_prop : ContinuousOn (fun z : ℝ => (t,z)) J) hMaps
  have hRatio : ContinuousOn (fun z => Ω (t,z) / partialV P r (t,z)) J :=
    hΩc.div hRc (fun z hz => (hr z hz).ne')
  have hF : ContinuousOn F J := (Real.continuous_rpow_const hε).comp_continuousOn
    (continuousOn_const.div hRatio (fun z hz =>
      (div_pos (hSol.2.2.2.2.2.1 _ (hMaps hz)) (hr z hz)).ne'))
  have hVJ : V ∈ J := ⟨hV.1, hV.2.trans hV₀⟩
  have hI : uIcc (0 : ℝ) V ⊆ J := by
    rw [uIcc_of_ge hV.2.le]
    exact Icc_subset_Ioo hV.1 hV₀
  have hCont := hF.continuousAt (isOpen_Ioo.mem_nhds hVJ)
  exact intervalIntegral.integral_hasDerivAt_right ((hF.mono hI).intervalIntegrable)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hF V hVJ) hCont

/-- The physical rectangle maps onto the closed rectangle used by the
renormalized estimates, including the seam and the zero edge. -/
theorem regionIIEpsilonPart2_chartImage {uIn t V W : ℝ} {χ : ℝ → ℝ}
    (hχ : BijOn χ (Icc V 0) (Icc W 0)) :
    (fun p : ℝ × ℝ => (p.1, χ p.2)) '' strip2 uIn t V = strip2 uIn t W := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, hq.2.1, hχ.mapsTo hq.2.2⟩
  · intro hp
    obtain ⟨z, hz, hEq⟩ := hχ.surjOn hp.2.2
    exact ⟨(p.1, z), ⟨hp.1, hp.2.1, hz⟩, Prod.ext rfl hEq⟩

/-- Along the outgoing terminal ray the Raychaudhuri equation makes the
Bondi lapse nondecreasing when radius is nonnegative and its slope is positive. -/
theorem regionIIEpsilonPart2_terminalGamma_mono {Λ t L b : ℝ}
    {P : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hCone : ∀ z ∈ Icc L b, (t,z) ∈ P)
    (hR : ∀ z ∈ Icc L b, 0 ≤ r (t,z))
    (hR' : ∀ z ∈ Icc L b, 0 < partialV P r (t,z)) :
    MonotoneOn (fun z => Gt36.bondiGamma P Ω r (t,z)) (Icc L b) := by
  let g := fun z => Gt36.bondiGamma P Ω r (t,z)
  have hp (z : ℝ) (hz : z ∈ Icc L b) : 0 < g z :=
    div_pos (hSol.2.2.2.2.2.1 _ (hCone z hz)) (hR' z hz)
  have hd (z : ℝ) (hz : z ∈ Icc L b) :
      HasDerivWithinAt (fun y => Real.log (g y))
        (r (t,z) * partialV P φ (t,z) ^ 2 / partialV P r (t,z)) (Icc L b) z :=
    solution_logGamma_derivative hSol hCone hR' hz
  have hm : MonotoneOn (fun z => Real.log (g z)) (Icc L b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    · exact fun z hz => (hd z hz).continuousWithinAt
    · exact fun z hz => (hd z (interior_subset hz)).mono interior_subset
    · intro z hz
      exact div_nonneg (mul_nonneg (hR z (interior_subset hz)) (sq_nonneg _))
        (hR' z (interior_subset hz)).le
  intro x hx y hy hxy
  exact (Real.log_le_log_iff (hp x hx) (hp y hy)).1 (hm hx hy hxy)

/-- Starting at the normalized centre with Bondi lapse two gives a
one-sided bound on the normalized chart's size on the negative terminal ray. -/
theorem regionIIEpsilonPart2_chart_abs_le {Λ t L V ε c : ℝ}
    {P : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hTV : |t| ≤ 1) (hε : 0 ≤ ε * (2 - ε))
    (hLV : L ≤ V) (hV : V ≤ 0)
    (hCone : ∀ z ∈ Icc L 0, (t,z) ∈ P)
    (hR : ∀ z ∈ Icc L 0, 0 ≤ r (t,z))
    (hR' : ∀ z ∈ Icc L 0, 0 < partialV P r (t,z))
    (hStart : Gt36.bondiGamma P Ω r (t,L) = 2) :
    ∀ z ∈ Icc V 0, |tildeVMap P c t ε Ω r z| ≤ |z| := by
  intro z hz
  let g := fun y => Gt36.bondiGamma P Ω r (t,y)
  let f : ℝ → ℝ := fun y => (2 * |t| ^ (c ^ 2) / g y) ^ (ε * (2 - ε))
  have hSub : Icc z 0 ⊆ Icc L 0 := Icc_subset_Icc_left (hLV.trans hz.1)
  have hLower (y : ℝ) (hy : y ∈ Icc L 0) : 2 ≤ g y := hStart ▸
    regionIIEpsilonPart2_terminalGamma_mono hSol hCone hR hR' ⟨le_rfl,hLV.trans hV⟩ hy hy.1
  have hBound (y : ℝ) (hy : y ∈ Icc L 0) : f y ∈ Icc 0 1 := by
    have hg : 0 < g y := two_pos.trans_le (hLower y hy)
    have hBase : 0 ≤ 2 * |t| ^ (c ^ 2) / g y := by positivity
    refine ⟨Real.rpow_nonneg hBase _, Real.rpow_le_one hBase ?_ hε⟩
    apply (div_le_one hg).2
    calc
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (abs_nonneg _) hTV (sq_nonneg _)) two_pos.le
      _ ≤ g y := by rw [mul_one]; exact hLower y hy
  have hMaps : MapsTo (fun y : ℝ => (t,y)) (Icc L 0) P := hCone
  have hΩc := hSol.2.2.1.continuousOn.comp (by fun_prop : ContinuousOn (fun z : ℝ => (t,z)) _) hMaps
  have hRc := (contDiffOn_partialV (n := 3) hSol.2.2.2.1 hSol.2.1).continuousOn.comp
    (by fun_prop : ContinuousOn (fun z : ℝ => (t,z)) _) hMaps
  have hGc : ContinuousOn g (Icc L 0) := hΩc.div hRc (fun y hy => (hR' y hy).ne')
  have hf : ContinuousOn f (Icc L 0) := (Real.continuous_rpow_const hε).comp_continuousOn
    (continuousOn_const.div hGc (fun y hy => (two_pos.trans_le (hLower y hy)).ne'))
  have hInt : IntervalIntegrable f volume z 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.2]
    exact hf.mono hSub
  have hNonneg : 0 ≤ ∫ y in z..0, f y :=
    intervalIntegral.integral_nonneg hz.2 (fun y hy => (hBound y (hSub hy)).1)
  have hLe := intervalIntegral.integral_mono_on hz.2 hInt
    (intervalIntegrable_const : IntervalIntegrable (fun _ => (1 : ℝ)) volume z 0)
    (fun y hy => (hBound y (hSub hy)).2)
  change |∫ y in (0 : ℝ)..z, f y| ≤ |z|
  rw [intervalIntegral.integral_symm (f := f) (μ := volume) z 0, abs_neg, abs_of_nonneg hNonneg]
  simpa [abs_of_nonpos hz.2] using hLe

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_fullChart_hasDerivAt
#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_chartImage
