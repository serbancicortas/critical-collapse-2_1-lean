module

public import CriticalCollapse.Proofs.Gt05b.RadialFactor

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set Filter Topology CentreExt DoubleNull

/-- Graph node GT-05#r-factorisation-wave-form:
within derivatives on a smaller uniquely differentiable patch agree with those
on the original domain. This preserves the frozen derivative convention. -/
theorem gt05_partialU_subset {P E : Set (ℝ × ℝ)} (hsub : P ⊆ E)
    (hs : UniqueDiffOn ℝ P) {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ P)
    (hf : DifferentiableWithinAt ℝ f E q) : partialU E f q = partialU P f q := by
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
    (fderivWithin_subset hsub (hs q hq) hf).symm

/-- Graph node GT-05#r-factorisation-wave-form:
the source integral computed in the original domain agrees with its patch
version on any smaller radial patch. -/
theorem gt05_radialFactor_subset {P E : Set (ℝ × ℝ)} (hsub : P ⊆ E)
    (hs : UniqueDiffOn ℝ P) (hstar : Loc4b.RhoStar P)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f E) :
    EqOn (radialFactor E f) (radialFactor P f) P := by
  intro q hq
  unfold radialFactor Loc4b.avgI
  apply intervalIntegral.integral_congr
  intro s hs'
  simp only [pow_zero, one_mul]
  have hsq := hstar q hq s (by simpa only [uIcc_of_le zero_le_one] using hs')
  exact gt05_partialU_subset hsub hs hsq (hf.differentiableOn one_ne_zero _ (hsub hsq))

/-- Graph node GT-05#r-factorisation-wave-form,
s0 domain geometry: every centre point of a relatively open radial triangle
has a compact convex radial neighbourhood patch within that domain. This is a
local conclusion and imposes no global radial-star condition on the domain. -/
theorem gt05_radialPatch_nearCentre {t₀ δ t : ℝ} (hδ : 0 < δ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hp : (0, t) ∈ U ∩ Loc4.deltaJ t₀ δ) :
    ∃ P : Set (ℝ × ℝ), IsCompact P ∧ Convex ℝ P ∧ Loc4b.RhoStar P ∧
      UniqueDiffOn ℝ P ∧ P ⊆ U ∩ Loc4.deltaJ t₀ δ ∧ (0, t) ∈ P ∧
      P ∈ 𝓝[U ∩ Loc4.deltaJ t₀ δ] (0, t) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp.1)
  let P := Loc4.deltaJ t₀ δ ∩ Metric.closedBall (0, t) (ε / 2)
  have hconv : Convex ℝ P := (Loc4.convex_deltaJ t₀ δ).inter (convex_closedBall _ _)
  have hc : IsCompact P := (Loc4b.isCompact_deltaJ t₀ δ).inter_right Metric.isClosed_closedBall
  have hsub : P ⊆ U ∩ Loc4.deltaJ t₀ δ := by
    intro q hq
    exact ⟨hball (show dist q (0, t) < ε from
      lt_of_le_of_lt hq.2 (by linarith)), hq.1⟩
  have hstar : Loc4b.RhoStar P := by
    intro q hq s hs
    refine ⟨Loc4b.rhoStar_deltaJ t₀ δ q hq.1 s hs, ?_⟩
    change dist (Loc4b.scaleRho s q) (0, t) ≤ ε / 2
    have hh : dist (Loc4b.scaleRho s q) (0, t) ≤ dist q (0, t) := by
      simpa only [dist_eq_norm, Loc4b.scaleRho, mul_zero] using
        Loc4b.norm_scaleRho_sub hs (0, t) q
    exact hh.trans hq.2
  have hcl := Loc4b.subset_closure_interior_deltaJ t₀ hδ hp.2
  obtain ⟨z, hzT, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (by positivity)
  have hzB : z ∈ interior (Metric.closedBall (0, t) (ε / 2)) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (by simpa only [Metric.mem_ball, dist_comm] using hdist)
  have hint : (interior P).Nonempty := by
    refine ⟨z, ?_⟩
    change z ∈ interior (Loc4.deltaJ t₀ δ ∩ Metric.closedBall (0, t) (ε / 2))
    rw [interior_inter]
    exact ⟨hzT, hzB⟩
  have hs : UniqueDiffOn ℝ P := uniqueDiffOn_convex hconv hint
  have hpP : (0, t) ∈ P := ⟨hp.2, Metric.mem_closedBall_self (by positivity)⟩
  have hn : P ∈ 𝓝[U ∩ Loc4.deltaJ t₀ δ] (0, t) := by
    have hb : Metric.closedBall (0, t) (ε / 2) ∈ 𝓝[U ∩ Loc4.deltaJ t₀ δ] (0, t) :=
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds _ (by positivity))
    filter_upwards [self_mem_nhdsWithin, hb] with q hq hqb
    exact ⟨hq.2, hqb⟩
  exact ⟨P, hc, hconv, hstar, hs, hsub, hpP, hn⟩

/-- Graph node GT-05#r-factorisation-wave-form:
`R` is `C^k` locally at each centre point of an s0 domain. The source integral
uses the original within-domain derivative, even though its proof localises to
a compact convex radial patch. -/
theorem gt05_radialFactor_contDiffWithinAt_centre {t₀ δ t : ℝ} (hδ : 0 < δ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (U ∩ Loc4.deltaJ t₀ δ))
    (hp : (0, t) ∈ U ∩ Loc4.deltaJ t₀ δ) :
    ContDiffWithinAt ℝ k (radialFactor (U ∩ Loc4.deltaJ t₀ δ) f)
      (U ∩ Loc4.deltaJ t₀ δ) (0, t) := by
  obtain ⟨P, hc, hv, hstar, hs, hsub, hpP, hn⟩ := gt05_radialPatch_nearCentre hδ hU hp
  have hP := gt05_radialFactor_contDiffOn hc hv hstar hs (hf.mono hsub)
  have he := gt05_radialFactor_subset hsub hs hstar
    (hf.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1)))
  exact ((hP.congr he) (0, t) hpP).mono_of_mem_nhdsWithin hn

/-- Graph node GT-05#r-factorisation-wave-form:
the exact centre identity `Rρ=½rρρ` on any relatively open radial triangle,
without assuming that the entire original domain is radial-star-shaped. -/
theorem gt05_radialFactor_centreDerivative_local {t₀ δ t : ℝ} (hδ : 0 < δ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    (hsE : UniqueDiffOn ℝ (U ∩ Loc4.deltaJ t₀ δ))
    (hf : ContDiffOn ℝ 2 f (U ∩ Loc4.deltaJ t₀ δ))
    (hp : (0, t) ∈ U ∩ Loc4.deltaJ t₀ δ) :
    partialU (U ∩ Loc4.deltaJ t₀ δ) (radialFactor (U ∩ Loc4.deltaJ t₀ δ) f) (0, t) =
      (1 / 2 : ℝ) * partialU (U ∩ Loc4.deltaJ t₀ δ)
        (partialU (U ∩ Loc4.deltaJ t₀ δ) f) (0, t) := by
  let E := U ∩ Loc4.deltaJ t₀ δ
  obtain ⟨P, hc, hv, hstar, hs, hsub, hpP, -⟩ := gt05_radialPatch_nearCentre hδ hU hp
  have he := gt05_radialFactor_subset hsub hs hstar (hf.of_le (by norm_num))
  have hReg : ContDiffWithinAt ℝ 1 (radialFactor E f) E (0, t) :=
    gt05_radialFactor_contDiffWithinAt_centre hδ hU hf hp
  have hUeq : EqOn (partialU E f) (partialU P f) P := fun q hq =>
    gt05_partialU_subset hsub hs hq (hf.differentiableOn (by norm_num) q (hsub hq))
  calc
    partialU E (radialFactor E f) (0, t) = partialU P (radialFactor E f) (0, t) :=
      gt05_partialU_subset hsub hs hpP (hReg.differentiableWithinAt one_ne_zero)
    _ = partialU P (radialFactor P f) (0, t) := DoubleNull.partialU_congr he hpP
    _ = (1 / 2 : ℝ) * partialU P (partialU P f) (0, t) :=
      gt05_radialFactor_centreDerivative hc hv hstar hs (hf.mono hsub) hpP
    _ = (1 / 2 : ℝ) * partialU P (partialU E f) (0, t) := by
      rw [DoubleNull.partialU_congr hUeq hpP]
    _ = (1 / 2 : ℝ) * partialU E (partialU E f) (0, t) := by
      rw [← gt05_partialU_subset hsub hs hpP
        (DoubleNull.differentiableWithinAt_partialU hf hsE hp)]

/-- Graph node GT-05#r-factorisation-wave-form:
a centre point has a whole relative neighbourhood on which the original integral
factor is `C^k` and `f=ρR`. This proves the centre-local reading without adding a
global radial-star hypothesis. -/
theorem gt05_factorisation_nearCentre {t₀ δ t : ℝ} (hδ : 0 < δ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f (U ∩ Loc4.deltaJ t₀ δ))
    (hz : ∀ s, (0, s) ∈ U ∩ Loc4.deltaJ t₀ δ → f (0, s) = 0)
    (hp : (0, t) ∈ U ∩ Loc4.deltaJ t₀ δ) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (0, t) ∈ V ∧
      ContDiffOn ℝ k (radialFactor (U ∩ Loc4.deltaJ t₀ δ) f)
        (V ∩ (U ∩ Loc4.deltaJ t₀ δ)) ∧
      (∀ q ∈ V ∩ (U ∩ Loc4.deltaJ t₀ δ),
        ContDiffWithinAt ℝ k (radialFactor (U ∩ Loc4.deltaJ t₀ δ) f)
          (U ∩ Loc4.deltaJ t₀ δ) q) ∧
      EqOn f (fun q => q.1 * radialFactor (U ∩ Loc4.deltaJ t₀ δ) f q)
        (V ∩ (U ∩ Loc4.deltaJ t₀ δ)) := by
  let E := U ∩ Loc4.deltaJ t₀ δ
  obtain ⟨P, hc, hv, hstar, hs, hsub, -, hn⟩ := gt05_radialPatch_nearCentre hδ hU hp
  obtain ⟨V, hV, hpV, hVP⟩ := mem_nhdsWithin.mp hn
  have hregP := gt05_radialFactor_contDiffOn hc hv hstar hs (hf.mono hsub)
  have he := gt05_radialFactor_subset hsub hs hstar
    (hf.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1)))
  have hreg : ContDiffOn ℝ k (radialFactor E f) P := hregP.congr he
  have hlocal : ∀ q ∈ V ∩ E, ContDiffWithinAt ℝ k (radialFactor E f) E q := by
    intro q hq
    exact (hreg q (hVP hq)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨V, hV, hq.1, hVP⟩)
  refine ⟨V, hV, hpV, fun q hq => (hlocal q hq).mono inter_subset_right, hlocal, ?_⟩
  intro q hq
  have hqP := hVP hq
  calc
    f q = q.1 * radialFactor P f q :=
      gt05_factorisation_on_radialDomain hs hstar
        ((hf.mono hsub).of_le (by exact_mod_cast (by omega : 1 ≤ k + 1)))
        (fun s hs => hz s (hsub hs)) hqP
    _ = q.1 * radialFactor E f q := by rw [he hqP]

end CriticalCollapse.Gt05b
