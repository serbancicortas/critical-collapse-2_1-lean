module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set DoubleNull B0

/-- Graph node COV-RESTRICT-BG, derivative adapter:
all pure V jets through the available classical order agree after restriction,
including the new initial edge. -/
theorem iteratePartialV_subset {D Q : Set (ℝ × ℝ)} (hsub : Q ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q) (j : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f D) :
    EqOn ((partialV Q)^[j] f) ((partialV D)^[j] f) Q := by
  induction j generalizing f with
  | zero => intro p hp; rfl
  | succ j ih =>
    have hd : DifferentiableOn ℝ f D := hf.differentiableOn (by simp)
    have he : EqOn (partialV Q f) (partialV D f) Q :=
      fun p hp => Model2.partialV_subset hsub hQ hp (hd p (hsub hp))
    intro p hp
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Calc.iterate_partialV_congr j he hp]
    exact ih (DoubleNull.contDiffOn_partialV (n := (j : ℕ∞))
      (by simpa using hf) hD) hp

/-- Graph node COV-RESTRICT-BG, exterior geometry:
the restricted nondegenerate exterior rectangle has unique within-domain derivatives. -/
theorem uniqueDiffOn_regionExt {uIn V0 : ℝ} (hV0 : 0 < V0) :
    UniqueDiffOn ℝ (regionExt uIn V0) := by
  have heq : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [regionExt, mem_ofPred_eq, mem_prod, mem_Ico, mem_Icc]
    tauto
  rw [heq]
  exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)

/-- Graph node COV-RESTRICT-BG, mixed-jet
regularity from the equations: a C3/C4/C3 solution with nonzero radius has the
additional mixed regularity needed by the full H1-H13 restriction. This does not
assume classical C5 radius or classical C4 scalar regularity. -/
theorem mixedJetRegularity {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hr0 : ∀ p ∈ D, r p ≠ 0) :
    ContDiffOn ℝ 2 (partialU D (partialV D φ)) D ∧
    ContDiffOn ℝ 3 (partialU D (partialV D r)) D ∧
    ContDiffOn ℝ 2 (partialU D (partialV D (fun p => Real.log (Ω p)))) D := by
  obtain ⟨hk, hD, hΩ, hr, hφ, hΩpos, heq⟩ := hs
  have hr3 : ContDiffOn ℝ 3 r D := hr.of_le (by norm_num)
  have hru : ContDiffOn ℝ 2 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU hr3 hD
  have hrv : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV hr3 hD
  have hφu : ContDiffOn ℝ 2 (partialU D φ) D :=
    DoubleNull.contDiffOn_partialU hφ hD
  have hφv : ContDiffOn ℝ 2 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV hφ hD
  have hφrhs : ContDiffOn ℝ 2
      (fun p => (-(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p) /
        (2 * r p)) D :=
    ((hru.mul hφv).neg.sub (hrv.mul hφu)).div
      (contDiffOn_const.mul (hr.of_le (by norm_num))) (fun p hp => mul_ne_zero (by norm_num) (hr0 p hp))
  have hrrhs : ContDiffOn ℝ 3 (fun p => (Λ * Ω p * r p) / 2) D :=
    ((contDiffOn_const.mul hΩ).mul hr3).div_const 2
  have hlrhs : ContDiffOn ℝ 2
      (fun p => (-2 * partialU D φ p * partialV D φ p + Λ * Ω p) / 2) D :=
    (((contDiffOn_const.mul hφu).mul hφv).add
      (contDiffOn_const.mul (hΩ.of_le (by norm_num)))).div_const 2
  refine ⟨hφrhs.congr ?_, hrrhs.congr ?_, hlrhs.congr ?_⟩
  · intro p hp
    have hh := (heq p hp).1
    exact (eq_div_iff (mul_ne_zero (by norm_num) (hr0 p hp))).mpr (by nlinarith)
  · intro p hp
    have hh := (heq p hp).2.1
    linarith
  · intro p hp
    have hh := (heq p hp).2.2.1
    linarith

/-- Graph node COV-RESTRICT-BG, mixed-jet adapter:
the additional regularity of the source mixed partial transports all its pure V
jets; the base mixed partial itself is transported using C2 regularity. -/
theorem mixedIteratePartialV_subset {D Q : Set (ℝ × ℝ)} (hsub : Q ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q) (j : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (hUV : ContDiffOn ℝ j (partialU D (partialV D f)) D) :
    EqOn ((partialV Q)^[j] (partialU Q (partialV Q f)))
      ((partialV D)^[j] (partialU D (partialV D f))) Q := by
  have hV : EqOn (partialV Q f) (partialV D f) Q := fun p hp =>
    Model2.partialV_subset hsub hQ hp (hf.differentiableOn (by norm_num) p (hsub hp))
  have hUVeq : EqOn (partialU Q (partialV Q f)) (partialU D (partialV D f)) Q := by
    intro p hp
    rw [DoubleNull.partialU_congr hV hp]
    exact Model2.partialU_subset hsub hQ hp
      (DoubleNull.differentiableWithinAt_partialV hf hD (hsub hp))
  intro p hp
  rw [Calc.iterate_partialV_congr j hUVeq hp]
  exact iteratePartialV_subset hsub hD hQ j hUV hp

end CriticalCollapse.CovRootA
