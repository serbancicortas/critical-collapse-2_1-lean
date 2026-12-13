module

public import CriticalCollapse.Proofs.Mgp282.StepB
public import Mathlib.Analysis.Distribution.Distribution

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Distributions

/-- MASS-GAP L601–625: a continuous Bondi field regarded as a regular
distribution on the interior of its domain. This is the standard integral embedding. -/
noncomputable def regularDist (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    Distribution (⟨interior U, isOpen_interior⟩ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤ :=
  Distribution.ofFun _ f volume ⊤

/-- MASS-GAP L601–625: multiplication of a distribution by the smooth
radial coordinate, defined by multiplication on test functions. -/
noncomputable def distMulRadius {V : TopologicalSpace.Opens (ℝ × ℝ)}
    (T : Distribution V ℝ ⊤) : Distribution V ℝ ⊤ :=
  T.comp (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ)
    (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2)))

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): integration by parts
identifies the distributional directional derivative of a C¹ field with
its classical derivative on an open domain. -/
lemma distribution_ofFun_derivative {V : TopologicalSpace.Opens (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (v : ℝ × ℝ)
    (hf : DifferentiableOn ℝ f V) (hfc : ContinuousOn f V)
    (hdf : ContinuousOn (fun p => fderiv ℝ f p v) V) :
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) v (Distribution.ofFun V f volume ⊤) =
      (Distribution.ofFun V (fun p => fderiv ℝ f p v) volume ⊤ : Distribution V ℝ ⊤) := by
  have hfI := hfc.locallyIntegrableOn (μ := volume) V.isOpen.measurableSet
  have hdI := hdf.locallyIntegrableOn (μ := volume) V.isOpen.measurableSet
  ext τ
  let τd : TestFunction V ℝ ⊤ := TestFunction.lineDerivCLM ℝ v τ
  have ed : ∀ p, τd p = fderiv ℝ τ p v := by
    intro p
    simp only [τd, TestFunction.lineDerivCLM_apply, top_add, le_refl, ↓reduceIte]
    exact (τ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  have hi0 : Integrable (fun p => f p * τ p) := by
    simpa only [smul_eq_mul, mul_comm] using τ.integrable_smul hfI
  have hi1 : Integrable (fun p => fderiv ℝ f p v * τ p) := by
    simpa only [smul_eq_mul, mul_comm] using τ.integrable_smul hdI
  have hi2 : Integrable (fun p => f p * fderiv ℝ τ p v) := by
    simpa only [smul_eq_mul, mul_comm, ed] using τd.integrable_smul hfI
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi0
    (fun p hp => (hf p (τ.tsupport_subset hp)).differentiableAt
      (V.isOpen.mem_nhds (τ.tsupport_subset hp)))
    (fun p _ => (τ.contDiff.differentiable (by simp)).differentiableAt)
  rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply hfI, Distribution.ofFun_apply hdI]
  simp only [smul_eq_mul]
  change -(∫ p, τd p * f p) = ∫ p, τ p * fderiv ℝ f p v
  simp_rw [ed, mul_comm (fderiv ℝ τ _ v) (f _), mul_comm (τ _) (fderiv ℝ f _ v)]
  linarith only [hb]

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Distributions

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L601): regular distributions
respect equality on the source domain. -/
lemma regularDist_congr {U : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g U) : regularDist U f = regularDist U g := by
  apply Distribution.ofFun_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := interior U) isOpen_interior.measurableSet]
    with p hp
  exact he (interior_subset hp)

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): regular distributions
respect addition of continuous source fields. -/
lemma regularDist_add {U : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    regularDist U (fun p => f p + g p) = regularDist U f + regularDist U g :=
  Distribution.ofFun_add
    ((hf.mono interior_subset).locallyIntegrableOn isOpen_interior.measurableSet)
    ((hg.mono interior_subset).locallyIntegrableOn isOpen_interior.measurableSet)

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): regular distributions
respect scalar multiplication. -/
lemma regularDist_const_mul {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (c : ℝ) :
    regularDist U (fun p => c * f p) = c • regularDist U f :=
  Distribution.ofFun_smul c

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): multiplication by the
radial coordinate agrees with multiplication of regular fields. -/
lemma regularDist_radius_mul {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f U) :
    regularDist U (fun p => p.2 * f p) = distMulRadius (regularDist U f) := by
  have hfI := (hf.mono interior_subset).locallyIntegrableOn (μ := volume) isOpen_interior.measurableSet
  have hrI := ((continuous_snd.continuousOn.mul hf).mono interior_subset).locallyIntegrableOn
    (μ := volume) isOpen_interior.measurableSet
  ext τ
  change Distribution.ofFun _ (fun p => p.2 * f p) volume ⊤ τ =
    Distribution.ofFun _ f volume ⊤
      (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) contDiff_snd τ)
  rw [Distribution.ofFun_apply hrI, Distribution.ofFun_apply hfI]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by simp [TestFunction.bilinLeftCLM_apply]; ring)

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): a classical within-domain
partial is the corresponding distributional derivative on the interior. -/
lemma regularDist_derivative {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (v : ℝ × ℝ)
    (hf : DifferentiableOn ℝ f U)
    (hdf : ContinuousOn (fun p => fderivWithin ℝ f U p v) U) :
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) v (regularDist U f) =
      regularDist U (fun p => fderivWithin ℝ f U p v) := by
  let V : TopologicalSpace.Opens (ℝ × ℝ) := ⟨interior U, isOpen_interior⟩
  have he : EqOn (fun p => fderivWithin ℝ f U p v) (fun p => fderiv ℝ f p v) (interior U) :=
    fun p hp => by
      change fderivWithin ℝ f U p v = fderiv ℝ f p v
      rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)]
  have hd : DifferentiableOn ℝ f V := hf.mono interior_subset
  have hdc : ContinuousOn (fun p => fderiv ℝ f p v) V :=
    (hdf.mono interior_subset).congr (fun p hp => (he hp).symm)
  have hm := distribution_ofFun_derivative v hd hd.continuousOn hdc
  change Distribution.lineDerivCLM (n := ⊤) (k := ⊤) v (Distribution.ofFun V f volume ⊤) = _
  rw [hm]
  apply Distribution.ofFun_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := interior U) isOpen_interior.measurableSet]
    with p hp
  exact (he hp).symm

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Distributions

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): the test-function
operator is the ordinary directional derivative on smooth tests. -/
lemma test_direction_apply {V : TopologicalSpace.Opens (ℝ × ℝ)}
    (τ : TestFunction V ℝ ⊤) (v p : ℝ × ℝ) :
    (TestFunction.lineDerivCLM ℝ v τ : TestFunction V ℝ ⊤) p = fderiv ℝ τ p v := by
  simp only [TestFunction.lineDerivCLM_apply, top_add, le_refl, ↓reduceIte]
  exact (τ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): the distributional
Leibniz rule for the radial coordinate and any distribution. -/
lemma distribution_radius_derivative {V : TopologicalSpace.Opens (ℝ × ℝ)}
    (T : Distribution V ℝ ⊤) (v : ℝ × ℝ) :
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) v (distMulRadius T) =
      v.2 • T + distMulRadius (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) v T) := by
  let M : TestFunction V ℝ ⊤ →L[ℝ] TestFunction V ℝ ⊤ :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) contDiff_snd
  let D : TestFunction V ℝ ⊤ →L[ℝ] TestFunction V ℝ ⊤ := TestFunction.lineDerivCLM ℝ v
  have he : ∀ τ : TestFunction V ℝ ⊤, D (M τ) = M (D τ) + v.2 • τ := by
    intro τ
    ext p
    rw [test_direction_apply]
    have hm : (M τ : ℝ × ℝ → ℝ) = fun p => τ p * p.2 := rfl
    rw [hm]
    have hd := ((τ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    change fderiv ℝ ((τ : (ℝ × ℝ) → ℝ) * Prod.snd) p v = _
    rw [hd.fderiv]
    change _ = (D τ) p * p.2 + v.2 * τ p
    rw [test_direction_apply]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  ext τ
  change -T (M (D τ)) = v.2 * T τ - T (D (M τ))
  rw [he τ, map_add, map_smul]
  simp only [smul_eq_mul]
  ring

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): mixed derivatives
commute on distributions, proved by symmetry on smooth test functions. -/
lemma distribution_partials_commute {V : TopologicalSpace.Opens (ℝ × ℝ)}
    (T : Distribution V ℝ ⊤) :
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1) (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) T) =
      (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1) T) : Distribution V ℝ ⊤) := by
  let Du : TestFunction V ℝ ⊤ →L[ℝ] TestFunction V ℝ ⊤ := TestFunction.lineDerivCLM ℝ (1, 0)
  let Dr : TestFunction V ℝ ⊤ →L[ℝ] TestFunction V ℝ ⊤ := TestFunction.lineDerivCLM ℝ (0, 1)
  have he : ∀ τ : TestFunction V ℝ ⊤, Du (Dr τ) = Dr (Du τ) := by
    intro τ
    ext p
    have eu : (Du τ : ℝ × ℝ → ℝ) = partialU univ τ := by
      funext q
      rw [test_direction_apply]
      simp [partialU]
    have er : (Dr τ : ℝ × ℝ → ℝ) = partialV univ τ := by
      funext q
      rw [test_direction_apply]
      simp [partialV]
    rw [test_direction_apply, test_direction_apply, eu, er]
    have hc := DoubleNull.partialU_partialV_comm
      (τ.contDiff.of_le (by norm_num) |>.contDiffOn : ContDiffOn ℝ 2 τ univ)
      uniqueDiffOn_univ (mem_univ p) (by simp)
    simpa only [partialU, partialV, fderivWithin_univ] using hc
  ext τ
  change -(-T (Du (Dr τ))) = -(-T (Dr (Du τ)))
  rw [he τ]

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set MeasureTheory

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): subtraction of continuous
fields is respected by the integral embedding. -/
lemma regularDist_sub {U : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    regularDist U (fun p => f p - g p) = regularDist U f - regularDist U g := by
  have he : regularDist U (fun p => f p - g p) = regularDist U (fun p => f p + -g p) := rfl
  rw [he, regularDist_add (g := fun p => -g p) hf hg.neg]
  change regularDist U f + Distribution.ofFun _ (-g) volume ⊤ = regularDist U f - regularDist U g
  rw [Distribution.ofFun_neg]
  rfl

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): multiplication by r
is linear on distributions. -/
lemma distMulRadius_add {V : TopologicalSpace.Opens (ℝ × ℝ)}
    (T S : Distribution V ℝ ⊤) : distMulRadius (T + S) = distMulRadius T + distMulRadius S := by
  ext τ
  rfl

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): multiplication by r
commutes with a real scalar factor. -/
lemma distMulRadius_smul {V : TopologicalSpace.Opens (ℝ × ℝ)}
    (c : ℝ) (T : Distribution V ℝ ⊤) : distMulRadius (c • T) = c • distMulRadius T := by
  ext τ
  rfl

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): the classical time
partial represents the time derivative of the regular distribution. -/
lemma regularDist_partialU {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f U) (hdf : ContinuousOn (partialU U f) U) :
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (regularDist U f) =
      regularDist U (partialU U f) := regularDist_derivative (1, 0) hf hdf

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L603): the classical radial
partial represents the radial derivative of the regular distribution. -/
lemma regularDist_partialV {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f U) (hdf : ContinuousOn (partialV U f) U) :
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1) (regularDist U f) =
      regularDist U (partialV U f) := regularDist_derivative (0, 1) hf hdf

end CriticalCollapse.Mgp282
