module

public import CriticalCollapse.Proofs.Mgp282.LocalTests

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory
open scoped Distributions

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609): a coefficient with zero
time derivative commutes with the weak time derivative when tested locally. -/
lemma regularDist_weight_time {U : Set (ℝ × ℝ)} {f a : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hzero : ∀ p ∈ interior U, fderiv ℝ a p (1, 0) = 0)
    (τ : TestFunction (⟨interior U, isOpen_interior⟩ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤) :
    Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (regularDist U f)
        (testMul τ (ha.mono interior_subset)) =
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0)
        (regularDist U (fun p => a p * f p)) τ := by
  have hd : ContinuousOn (fun p => fderiv ℝ a p (1, 0)) (interior U) :=
    continuousOn_const.congr (fun p hp => hzero p hp)
  have h := ofFun_weighted_derivative (1, 0) (hf.mono interior_subset)
    (ha.mono interior_subset) hd τ
  have he : regularDist U (fun p => fderiv ℝ a p (1, 0) * f p) = 0 := by
    apply Eq.trans (Distribution.ofFun_congr_ae ?_) Distribution.ofFun_zero
    filter_upwards [ae_restrict_mem (μ := volume) (s := interior U) isOpen_interior.measurableSet]
      with p hp
    simp only [hzero p hp, zero_mul, Pi.zero_apply]
  change _ = _ - regularDist U (fun p => fderiv ℝ a p (1, 0) * f p) τ at h
  rw [he] at h
  simpa only [regularDist, zero_apply, sub_zero] using h

/-- Graph node MG-PSI-REG#stepCD, Step D (MASS-GAP L609–625), analytic
transformation core: testing Step C by a time-independent smooth weight
converts its two time terms into the time derivative of the weighted jet.
The radial flux is left as one distributional derivative plus a classical
error, so no derivative of the continuous highest jet is assumed. -/
lemma weighted_transport_distribution {U : Set (ℝ × ℝ)}
    {v vr F Fr lam g A C e J G : ℝ × ℝ → ℝ}
    (hv : ContinuousOn v U) (hvr : ContinuousOn vr U)
    (hlam : ContDiffOn ℝ (⊤ : ℕ∞) lam U)
    (hlu : ∀ p ∈ interior U, fderiv ℝ lam p (1, 0) = 0)
    (hblu : ∀ p ∈ interior U, fderiv ℝ (fun q => q.2 * lam q) p (1, 0) = 0)
    (hlr : ContinuousOn (fun p => fderiv ℝ lam p (0, 1)) (interior U))
    (hF : DifferentiableOn ℝ F U) (hFr : ContinuousOn Fr U)
    (hFder : EqOn (partialV U F) Fr U)
    (hA : ContinuousOn A U) (hC : DifferentiableOn ℝ C U)
    (hCr : ContinuousOn (partialV U C) U)
    (he : ContinuousOn e U) (hJ : ContinuousOn J U) (hG : ContinuousOn G U)
    (hg : EqOn g (fun p => 3 / 2 * (lam p * v p) + p.2 * lam p * vr p) U)
    (hflux : EqOn (fun p => lam p * Fr p) (fun p => A p + C p) U)
    (herr : ∀ p ∈ interior U, partialV U C p - fderiv ℝ lam p (0, 1) * Fr p = e p)
    (hsource : EqOn (fun p => lam p * J p) G U)
    (hStepC :
      3 • Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (regularDist U v) +
      2 • distMulRadius (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (regularDist U vr)) -
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
        (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1) (regularDist U F)) = regularDist U J) :
    2 • Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0) (regularDist U g) -
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1) (regularDist U A) =
      regularDist U (fun p => G p + e p) := by
  let V : TopologicalSpace.Opens (ℝ × ℝ) := ⟨interior U, isOpen_interior⟩
  let Du : Distribution V ℝ ⊤ →L[ℝ] Distribution V ℝ ⊤ := Distribution.lineDerivCLM (1, 0)
  let Dr : Distribution V ℝ ⊤ →L[ℝ] Distribution V ℝ ⊤ := Distribution.lineDerivCLM (0, 1)
  have hblam : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 * lam p) U :=
    contDiffOn_snd.mul hlam
  have heg : regularDist U g = (3 / 2 : ℝ) • regularDist U (fun p => lam p * v p) +
      regularDist U (fun p => p.2 * lam p * vr p) := by
    rw [regularDist_congr hg,
      regularDist_add (f := fun p => 3 / 2 * (lam p * v p))
        (g := fun p => p.2 * lam p * vr p)
        (continuousOn_const.mul (hlam.continuousOn.mul hv))
        ((continuous_snd.continuousOn.mul hlam.continuousOn).mul hvr), regularDist_const_mul]
  have heF : Dr (regularDist U F) = regularDist U Fr := by
    rw [regularDist_partialV hF (hFr.congr hFder), regularDist_congr hFder]
  have heFlux : regularDist U (fun p => lam p * Fr p) = regularDist U A + regularDist U C := by
    rw [regularDist_congr hflux, regularDist_add hA hC.continuousOn]
  have heError : regularDist U (partialV U C) -
      regularDist U (fun p => fderiv ℝ lam p (0, 1) * Fr p) = regularDist U e := by
    have hd : ContinuousOn (fun p => fderiv ℝ lam p (0, 1) * Fr p) (interior U) :=
      hlr.mul (hFr.mono interior_subset)
    have hloc := hd.locallyIntegrableOn (μ := volume) isOpen_interior.measurableSet
    have hdiff : regularDist U (fun p => partialV U C p - e p) =
        regularDist U (fun p => fderiv ℝ lam p (0, 1) * Fr p) := by
      apply Distribution.ofFun_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := interior U) isOpen_interior.measurableSet]
        with p hp
      have := herr p hp
      linarith
    rw [← hdiff, regularDist_sub hCr he]
    abel
  ext τ
  let η := testMul τ (hlam.mono interior_subset)
  have hCtest := congrArg (fun T : Distribution V ℝ ⊤ => T η) hStepC
  simp only [sub_apply, add_apply, smul_apply, nsmul_eq_mul] at hCtest
  change (3 : ℝ) * Du (regularDist U v) η + 2 * distMulRadius (Du (regularDist U vr)) η -
    Dr (Dr (regularDist U F)) η = regularDist U J η at hCtest
  have hRtest : distMulRadius (Du (regularDist U vr)) η =
      Du (regularDist U vr) (testMul τ (hblam.mono interior_subset)) := by
    change Du (regularDist U vr)
      (TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) contDiff_snd η) = _
    apply congrArg (Du (regularDist U vr))
    apply TestFunction.ext
    intro p
    change (τ p * lam p) * p.2 = τ p * (p.2 * lam p)
    ring
  rw [regularDist_weight_time hv hlam hlu τ, hRtest,
    regularDist_weight_time hvr hblam hblu τ, heF] at hCtest
  have hr := ofFun_weighted_derivative (0, 1) (hFr.mono interior_subset)
    (hlam.mono interior_subset) hlr τ
  change Dr (regularDist U Fr) η = Dr (regularDist U (fun p => lam p * Fr p)) τ -
    regularDist U (fun p => fderiv ℝ lam p (0, 1) * Fr p) τ at hr
  rw [heFlux, map_add, add_apply, regularDist_partialV hC hCr] at hr
  have hs : regularDist U J η = regularDist U G τ := by
    change (Distribution.ofFun V J volume ⊤) (testMul τ (hlam.mono interior_subset)) = _
    rw [ofFun_testMul (hJ.mono interior_subset) (hlam.mono interior_subset) τ]
    change regularDist U (fun p => lam p * J p) τ = regularDist U G τ
    rw [regularDist_congr hsource]
  rw [hr, hs] at hCtest
  have hgval : 2 * Du (regularDist U g) τ =
      3 * Du (regularDist U (fun p => lam p * v p)) τ +
        2 * Du (regularDist U (fun p => p.2 * lam p * vr p)) τ := by
    rw [heg, map_add, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have heval := congrArg (fun T : Distribution V ℝ ⊤ => T τ) heError
  change regularDist U (partialV U C) τ -
    regularDist U (fun p => fderiv ℝ lam p (0, 1) * Fr p) τ = regularDist U e τ at heval
  simp only [sub_apply, smul_apply, nsmul_eq_mul]
  change 2 * Du (regularDist U g) τ - Dr (regularDist U A) τ = _
  rw [regularDist_add hG he]
  change 2 * Du (regularDist U g) τ - Dr (regularDist U A) τ = regularDist U G τ + regularDist U e τ
  linarith only [hCtest, hgval, heval]

end CriticalCollapse.Mgp282
