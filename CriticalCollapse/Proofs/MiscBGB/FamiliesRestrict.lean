module

public import CriticalCollapse.Proofs.MiscBGB.Families
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 BdBondi

/-- S2-K20 chart restriction (BDFAM-CLOSE section 2.6):
the complete outgoing slopes of the Bondi families are unchanged
when restricted to a region with unique differentiation. The fields
may have different global extensions off the smaller region. -/
theorem kFamily_slope_restrict {D R : Set (ℝ × ℝ)} {O r phi O' r' phi' : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hR : UniqueDiffOn ℝ R) (hsub : R ⊆ D)
    (hO : EqOn O O' R) (hr : EqOn r r' R) (hphi : EqOn phi phi' R)
    (hOc : ∀ k : ℕ, ContDiffOn ℝ k O D) (hrc : ∀ k : ℕ, ContDiffOn ℝ k r D)
    (hpc : ∀ k : ℕ, ContDiffOn ℝ k phi D)
    (hrv : ∀ p ∈ D, partialV D r p ≠ 0) (q : KFamily) :
    EqOn (partialV D (q.value D O r phi))
      (partialV R (q.value R O' r' phi')) R := by
  have hdiff {f : ℝ × ℝ → ℝ} (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) :
      DifferentiableOn ℝ f D := (hf 1).differentiableOn (by norm_num)
  have transferV {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R)
      (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) : EqOn (partialV D f) (partialV R g) R := by
    intro p hp
    exact (Model2.partialV_subset hsub hR hp (hdiff hf p (hsub hp))).symm.trans
      (Calc.partialV_congr hfg hp)
  have transferU {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R)
      (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) : EqOn (partialU D f) (partialU R g) R := by
    intro p hp
    exact (Model2.partialU_subset hsub hR hp (hdiff hf p (hsub hp))).symm.trans
      (Calc.partialU_congr hfg hp)
  have hVR := transferV hr hrc
  have hUR := transferU hr hrc
  have hvc (k : ℕ) : ContDiffOn ℝ k (partialV D r) D :=
    Calc.contDiffOn_partialV hD (hrc (k + 1))
  have step {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R)
      (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) :
      EqOn (radial D r f) (radial R r' g) R ∧
      ∀ k : ℕ, ContDiffOn ℝ k (radial D r f) D := by
    refine ⟨?_,?_⟩
    · intro p hp
      simp only [radial, transferV hfg hf hp, hVR hp]
    · intro k
      exact (Calc.contDiffOn_partialV hD (hf (k + 1))).div (hvc k) hrv
  have iterate (j : ℕ) {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R)
      (hf : ∀ k : ℕ, ContDiffOn ℝ k f D) :
      EqOn ((radial D r)^[j] f) ((radial R r')^[j] g) R ∧
      ∀ k : ℕ, ContDiffOn ℝ k ((radial D r)^[j] f) D := by
    induction j with
    | zero => exact ⟨hfg,hf⟩
    | succ j ih =>
      simpa only [Function.iterate_succ_apply'] using step ih.1 ih.2
  cases q with
  | gamma i =>
    have hg : EqOn (bondiGamma D O r) (bondiGamma R O' r') R := by
      intro p hp
      simp only [bondiGamma,hO hp,hVR hp]
    have hgc (k : ℕ) : ContDiffOn ℝ k (bondiGamma D O r) D := (hOc k).div (hvc k) hrv
    exact transferV (iterate i.val hg hgc).1 (iterate i.val hg hgc).2
  | gammabar i =>
    have hg : EqOn (bondiGammabar D r) (bondiGammabar R r') R := by
      intro p hp
      simp only [bondiGammabar,hUR hp]
    have hgc (k : ℕ) : ContDiffOn ℝ k (bondiGammabar D r) D := by
      unfold bondiGammabar
      exact contDiffOn_const.mul (Calc.contDiffOn_partialU hD (hrc (k + 1)))
    exact transferV (iterate (i.val + 1) hg hgc).1 (iterate (i.val + 1) hg hgc).2
  | scalar i =>
    exact transferV (iterate (i.val + 1) hphi hpc).1 (iterate (i.val + 1) hphi hpc).2
  | radialNull =>
    have hpcU (k : ℕ) : ContDiffOn ℝ k (partialU D phi) D :=
      Calc.contDiffOn_partialU hD (hpc (k + 1))
    have hh := step (transferU hphi hpc) hpcU
    exact transferV hh.1 hh.2

end CriticalCollapse.MiscBGB
