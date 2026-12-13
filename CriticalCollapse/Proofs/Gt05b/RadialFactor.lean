module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.AvgR
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set Filter Topology CentreExt DoubleNull

/-- The factor `R(ρ,t)=∫₀¹ ∂ρ f(sρ,t) ds`,.
Here `E` is the domain in `(ρ,t)` coordinates and `∂ρ` is the frozen first partial. -/
noncomputable def radialFactor (E : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  Loc4b.avgI 0 (partialU E f)

/-- Graph node GT-05#r-factorisation-wave-form:
the integral's centre value is the radial radius derivative. No radial-domain
assumption is needed for this value identity. -/
theorem gt05_radialFactor_centre (E : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (t : ℝ) :
    radialFactor E f (0, t) = partialU E f (0, t) := by
  simp [radialFactor, Loc4b.avgI, Loc4b.scaleRho]

/-- Graph node GT-05#r-factorisation-wave-form:
`r=ρR` on each radial segment contained in the domain, by the one-dimensional
fundamental theorem of calculus. `RhoStar` states this segment condition explicitly. -/
theorem gt05_factorisation_on_radialDomain {E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hs : UniqueDiffOn ℝ E) (hstar : Loc4b.RhoStar E) (hf : ContDiffOn ℝ 1 f E)
    (hzero : ∀ t, (0, t) ∈ E → f (0, t) = 0) {q : ℝ × ℝ} (hq : q ∈ E) :
    f q = q.1 * radialFactor E f q := by
  have hpath : MapsTo (fun s : ℝ => Loc4b.scaleRho s q) (Icc 0 1) E :=
    fun s hs => hstar q hq s hs
  have hcont : ContinuousOn (fun s => f (Loc4b.scaleRho s q)) (Icc 0 1) :=
    Loc4b.continuousOn_comp_scale hstar hf.continuousOn hq
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => f (Loc4b.scaleRho s q))
        (q.1 * partialU E f (Loc4b.scaleRho s q)) (Icc 0 1) s := by
    intro s hs'
    have hd := (hf.differentiableOn one_ne_zero _ (hpath hs')).hasFDerivWithinAt
    have hp : HasDerivAt (fun s : ℝ => Loc4b.scaleRho s q) (q.1, 0) s := by
      simpa only [Loc4b.scaleRho, one_mul, id_eq] using
        ((hasDerivAt_id s).mul_const q.1).prodMk (hasDerivAt_const s q.2)
    have hh := hd.comp_hasDerivWithinAt s hp.hasDerivWithinAt hpath
    convert hh using 1
    · rfl
    · rw [clm_apply_pair]
      simp [partialU]
  have hUc : ContinuousOn (partialU E f) E :=
    (contDiffOn_partialU (n := 0) (by simpa using hf) hs).continuousOn
  have hi := Loc4b.intI hstar 0 hUc hq
  simp only [pow_zero, one_mul] at hi
  have hi' := hi.const_mul q.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun s hs' => (hderiv s ⟨hs'.1.le, hs'.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs'.1 hs'.2)) hi'
  rw [intervalIntegral.integral_const_mul] at he
  have hz : f (0, q.2) = 0 := hzero q.2 (by simpa [Loc4b.scaleRho] using hpath (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
  simpa [radialFactor, Loc4b.avgI, Loc4b.scaleRho, hz] using he.symm

/-- Graph node GT-05#r-factorisation-wave-form,
regularity on a compact convex radial patch: `r∈C^{k+1}` implies `R∈C^k`.
This is the landed differentiation-under-the-integral theorem, with every
geometric premise displayed rather than added to the graph contract silently. -/
theorem gt05_radialFactor_contDiffOn {E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hc : IsCompact E) (hv : Convex ℝ E) (hstar : Loc4b.RhoStar E)
    (hs : UniqueDiffOn ℝ E) (hf : ContDiffOn ℝ (k + 1 : ℕ) f E) :
    ContDiffOn ℝ k (radialFactor E f) E := by
  have hu : ContDiffOn ℝ k (partialU E f) E := by
    have hh : ContDiffOn ℝ ((k : ℕ∞) + 1) f E := by
      convert hf using 1
      simp
    exact contDiffOn_partialU hh hs
  exact Loc4b.contDiffOn_avgI hc hv hstar hs k 0 hu

/-- Graph node GT-05#r-factorisation-wave-form:
at the centre of a compact convex radial patch, `Rρ=½rρρ`. -/
theorem gt05_radialFactor_centreDerivative {E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hc : IsCompact E) (hv : Convex ℝ E) (hstar : Loc4b.RhoStar E)
    (hs : UniqueDiffOn ℝ E) (hf : ContDiffOn ℝ 2 f E) {t : ℝ} (ht : (0, t) ∈ E) :
    partialU E (radialFactor E f) (0, t) =
      (1 / 2 : ℝ) * partialU E (partialU E f) (0, t) := by
  have hu : ContDiffOn ℝ 1 (partialU E f) E := contDiffOn_partialU hf hs
  rw [radialFactor, Loc4b.partialU_avgI hc hv hstar hs 0 hu ht]
  simp only [Loc4b.avgI, Loc4b.scaleRho, mul_zero, Nat.zero_add, pow_one]
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

end CriticalCollapse.Gt05b
