module

public import CriticalCollapse.Proofs.MiscBGB.Families
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 BdBondi

/-- S2-K20 on the closed background chart (BDFAM-CLOSE section 2.6):
C3 lapse/scalar and C4 radius regularity suffice for continuity of
every slope and equality with its restriction. No derivatives beyond
the order supplied by the source cone extension are needed. -/
theorem kFamily_closed_slope {D R : Set (ℝ × ℝ)} {O r phi O' r' phi' : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hR : UniqueDiffOn ℝ R) (hsub : R ⊆ D)
    (hO : EqOn O O' R) (hr : EqOn r r' R) (hphi : EqOn phi phi' R)
    (hOc : ContDiffOn ℝ 3 O D) (hrc : ContDiffOn ℝ 4 r D)
    (hpc : ContDiffOn ℝ 3 phi D)
    (hrv : ∀ p ∈ D, partialV D r p ≠ 0) (q : KFamily) :
    ContinuousOn (partialV D (q.value D O r phi)) D ∧
    EqOn (partialV D (q.value D O r phi))
      (partialV R (q.value R O' r' phi')) R := by
  have transferV {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R)
      (hf : ContDiffOn ℝ 1 f D) : EqOn (partialV D f) (partialV R g) R := by
    intro p hp
    exact (Model2.partialV_subset hsub hR hp
      (hf.differentiableOn one_ne_zero p (hsub hp))).symm.trans (Calc.partialV_congr hfg hp)
  have transferU {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R)
      (hf : ContDiffOn ℝ 1 f D) : EqOn (partialU D f) (partialU R g) R := by
    intro p hp
    exact (Model2.partialU_subset hsub hR hp
      (hf.differentiableOn one_ne_zero p (hsub hp))).symm.trans (Calc.partialU_congr hfg hp)
  have hVR := transferV hr (hrc.of_le (by norm_num))
  have hUR := transferU hr (hrc.of_le (by norm_num))
  have hvc : ContDiffOn ℝ 3 (partialV D r) D := Calc.contDiffOn_partialV hD hrc
  have step {f g : ℝ × ℝ → ℝ} {k : ℕ} (hk : k ≤ 3) (hfg : EqOn f g R)
      (hf : ContDiffOn ℝ (k + 1 : ℕ) f D) :
      EqOn (radial D r f) (radial R r' g) R ∧ ContDiffOn ℝ k (radial D r f) D := by
    refine ⟨?_, (Calc.contDiffOn_partialV hD hf).div (hvc.of_le (by exact_mod_cast hk)) hrv⟩
    intro p hp
    simp only [radial,hVR hp,transferV hfg (hf.of_le (by
      exact_mod_cast (show 1 ≤ k + 1 by omega))) hp]
  have iterate (j : ℕ) {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R)
      (hf : ContDiffOn ℝ 3 f D) (k : ℕ) (hk : j + k ≤ 3) :
      EqOn ((radial D r)^[j] f) ((radial R r')^[j] g) R ∧
      ContDiffOn ℝ k ((radial D r)^[j] f) D := by
    induction j generalizing k with
    | zero => exact ⟨hfg,hf.of_le (by exact_mod_cast (show k ≤ 3 by omega))⟩
    | succ j ih =>
      obtain ⟨hh,hc⟩ := ih (k + 1) (by omega)
      simpa only [Function.iterate_succ_apply'] using step (by omega : k ≤ 3) hh hc
  have finish {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) (hfg : EqOn f g R) :
      ContinuousOn (partialV D f) D ∧ EqOn (partialV D f) (partialV R g) R := by
    exact ⟨(Calc.contDiffOn_partialV (n := 0) hD (by exact hf)).continuousOn,transferV hfg hf⟩
  cases q with
  | gamma i =>
    have hg : EqOn (bondiGamma D O r) (bondiGamma R O' r') R := by
      intro p hp
      simp only [bondiGamma,hO hp,hVR hp]
    have hh := iterate i.val hg (hOc.div hvc hrv) 1 (by omega)
    exact finish hh.2 hh.1
  | gammabar i =>
    have hg : EqOn (bondiGammabar D r) (bondiGammabar R r') R := by
      intro p hp
      simp only [bondiGammabar,hUR hp]
    have hgc : ContDiffOn ℝ 3 (bondiGammabar D r) D :=
      contDiffOn_const.mul (Calc.contDiffOn_partialU hD hrc)
    have hh := iterate (i.val + 1) hg hgc 1 (by omega)
    exact finish hh.2 hh.1
  | scalar i =>
    have hh := iterate (i.val + 1) hphi hpc 1 (by omega)
    exact finish hh.2 hh.1
  | radialNull =>
    have hpcU : ContDiffOn ℝ 2 (partialU D phi) D := Calc.contDiffOn_partialU hD hpc
    have hh := step (by norm_num : 1 ≤ (3 : ℕ))
      (transferU hphi (hpc.of_le (by norm_num))) hpcU
    exact finish hh.2 hh.1

end CriticalCollapse.MiscBGB
