module

public import CriticalCollapse.Proofs.RrChainC.Bondi
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set

private theorem radialRegularity {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) :
    ∀ (j k : ℕ) {f : ℝ × ℝ → ℝ},
      ContDiffOn ℝ (k+j : ℕ) f D →
      ContDiffOn ℝ (k+j : ℕ) (fun p => (partialV D r p)⁻¹) D →
      ContDiffOn ℝ k ((radialOperator D r)^[j] f) D := by
  intro j
  induction j with
  | zero =>
    intro k f hf _
    simpa only [Nat.add_zero, Function.iterate_zero, id_eq] using hf
  | succ j ih =>
    intro k f hf hInv
    rw [Function.iterate_succ_apply]
    apply ih k
    · have hV : ContDiffOn ℝ (k+j : ℕ) (partialV D f) D :=
        Calc.contDiffOn_partialV hD (by simpa only [Nat.add_assoc] using hf)
      exact (hInv.of_le (by exact_mod_cast Nat.le_succ (k+j))).mul hV
    · exact hInv.of_le (by exact_mod_cast Nat.le_succ (k+j))

/-- RR-64-B2-SEAM (C23 §6.2). The Bondi fields and their radial
derivatives through order three have continuous representatives on the
physical strip. For the third radial derivative of (n\phi), the
scalar wave equation supplies the first outgoing derivative as a
twice continuously differentiable expression. -/
theorem rr64b2Seam_bondiPhysicalContinuity {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hClosure : D ⊆ closure (interior D))
    (hr : ∀ p ∈ D, 0 < r p) (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let γ := fun p => Ω p / partialV D r p
    let γbar := fun p => -2 * partialU D r p
    let nφ := partialU D φ
    ∀ j : ℕ, j ≤ 3 →
      ContinuousOn ((radialOperator D r)^[j] γ) D ∧
      ContinuousOn ((radialOperator D r)^[j] γbar) D ∧
      ContinuousOn ((radialOperator D r)^[j] φ) D ∧
      ContinuousOn ((radialOperator D r)^[j] nφ) D := by
  intro γ γbar nφ j hj
  have hD := hSol.2.1
  have hΩ := hSol.2.2.1
  have hr₄ := hSol.2.2.2.1
  have hφ := hSol.2.2.2.2.1
  have hrv : ContDiffOn ℝ 3 (partialV D r) D := DoubleNull.contDiffOn_partialV hr₄ hD
  have hru : ContDiffOn ℝ 3 (partialU D r) D := DoubleNull.contDiffOn_partialU hr₄ hD
  have hφv : ContDiffOn ℝ 2 (partialV D φ) D := DoubleNull.contDiffOn_partialV hφ hD
  have hnφ : ContDiffOn ℝ 2 nφ D := DoubleNull.contDiffOn_partialU hφ hD
  have hinv := hrv.inv (fun p hp => (hv p hp).ne')
  have hγ : ContDiffOn ℝ 3 γ D := hΩ.div hrv (fun p hp => (hv p hp).ne')
  have hγbar : ContDiffOn ℝ 3 γbar D := contDiffOn_const.mul hru
  have hj' : ((0+j : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (Nat.zero_add j ▸ hj)
  have continuousRadial {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) :
      ContinuousOn ((radialOperator D r)^[j] f) D :=
    (radialRegularity hD j 0 (hf.of_le hj') (hinv.of_le hj')).continuousOn
  refine ⟨continuousRadial hγ, continuousRadial hγbar, continuousRadial hφ, ?_⟩
  cases j with
  | zero => simpa only [Function.iterate_zero, id_eq] using hnφ.continuousOn
  | succ j =>
    rw [Function.iterate_succ_apply]
    have hφwave : EqOn (partialV D nφ)
        (fun p => -(partialU D r p * partialV D φ p + partialV D r p * nφ p)/(2*r p)) D := by
      intro p hp
      have hWave := (hSol.2.2.2.2.2.2 p hp).1
      have hComm := DoubleNull.partialU_partialV_comm
        (hφ.of_le (by norm_num)) hD hp (hClosure hp)
      change partialU D (partialV D φ) p = partialV D nφ p at hComm
      rw [← hComm]
      dsimp only [nφ]
      apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (hr p hp).ne')).2
      nlinarith only [hWave]
    have hr₂ : ContDiffOn ℝ 2 r D := hr₄.of_le (by norm_num)
    have hWaveRegular : ContDiffOn ℝ 2 (partialV D nφ) D := by
      apply ContDiffOn.congr _ hφwave
      exact (((hru.of_le (by norm_num)).mul hφv).add
        ((hrv.of_le (by norm_num)).mul hnφ)).neg.div
        (contDiffOn_const.mul hr₂) (fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne')
    have hFirst : ContDiffOn ℝ 2 (radialOperator D r nφ) D :=
      (hinv.of_le (by norm_num)).mul hWaveRegular
    have hj₂ : ((0+j : ℕ) : WithTop ℕ∞) ≤ 2 := by
      exact_mod_cast (show 0+j ≤ 2 by omega)
    exact (radialRegularity hD j 0 (hFirst.of_le hj₂)
      (hinv.of_le (hj₂.trans (by norm_num)))).continuousOn

end CriticalCollapse.RrChainC
