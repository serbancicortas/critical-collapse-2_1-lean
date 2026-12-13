module

public import CriticalCollapse.Proofs.RiiOwnerC.ThirdTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory DoubleNull

/-- Auxiliary calculus for the differentiated lapse wave equation at paper
L.1752 and L.1793: two within-domain derivatives preserve a constant factor. -/
theorem partialV2_const_mul {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (a : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => a * f q)) p =
      a * partialV D (partialV D f) p := by
  have hc : partialV D (fun _ => a) = (fun _ => (0 : ℝ)) := by
    funext q; simp [partialV]
  have hz : partialV D (fun _ => (0 : ℝ)) = (fun _ => (0 : ℝ)) := by
    funext q; simp [partialV]
  simpa only [hc, hz, zero_mul, add_zero, zero_add, mul_zero] using
    partialV2_mul hD (contDiffOn_const (c := a)) hf hp

/-- Auxiliary identity for #lapse-second-derivatives (arXiv v1 L.1811):
the differentiated lapse wave source, with the scalar jets in source order,
on the entire within-domain carrier, including edges. -/
theorem lapseSecond_source {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => (Λ/2)*Ω2 q - partialU D φ q * partialV D φ q) p =
      (Λ/2)*partialV D Ω2 p -
        partialU D (partialV D φ) p * partialV D φ p -
        partialU D φ p * partialV D (partialV D φ) p := by
  have hO := hs.2.2.1.differentiableOn (by norm_num) p hp
  have hpu := (contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hs.2.1).differentiableOn (by norm_num) p hp
  have hpv := (contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1).differentiableOn (by norm_num) p hp
  have hc : partialV D (fun _ => Λ/2) p = 0 := by simp [partialV]
  rw [partialV_sub (f := fun q => (Λ/2)*Ω2 q)
      (g := fun q => partialU D φ q * partialV D φ q)
      (hs.2.1 p hp) (hO.const_mul (Λ/2)) (hpu.mul hpv),
    partialV_mul (hs.2.1 p hp) (differentiableWithinAt_const (c := Λ/2)) hO,
    partialV_mul (hs.2.1 p hp) hpu hpv, hc,
    Calc.partialV_partialU_comm hs.2.1 hcl (hs.2.2.2.2.1.of_le (by norm_num)) hp]
  ring

/-- Auxiliary integral identity for #lapse-second-derivatives (paper
L.1752): the second lapse derivative equals its matching-curve trace plus
the literal three-term differentiated wave integral. -/
theorem lapseSecond_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) (hua : u ≤ a)
    (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D) :
    let l := fun q => Real.log (Ω2 q)
    partialV D (partialV D l) (u,V) = partialV D (partialV D l) (a,V) +
      ∫ t in a..u, (Λ/2)*partialV D Ω2 (t,V) -
        partialU D (partialV D φ) (t,V) * partialV D φ (t,V) -
        partialU D φ (t,V) * partialV D (partialV D φ) (t,V) := by
  intro l
  have hl : ContDiffOn ℝ 3 l D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlvv : ContDiffOn ℝ 1 (partialV D (partialV D l)) D :=
    contDiffOn_partialV (contDiffOn_partialV hl hs.2.1) hs.2.1
  have hw : EqOn (partialU D (partialV D l))
      (fun q => (Λ/2)*Ω2 q - partialU D φ q * partialV D φ q) D := by
    intro q hq
    have H := (hs.2.2.2.2.2.2 q hq).2.2.1
    dsimp only
    linarith only [H]
  rw [RiiOwnerB.partialU_integral hs.2.1 hlvv hua hseg]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_ge hua] at ht
  have hp := hseg t ht
  dsimp only
  rw [partialU_partialV_comm (contDiffOn_partialV hl hs.2.1) hs.2.1 hp (hcl hp),
    partialV_congr hw hp, lapseSecond_source hs hcl hp]

/-- Auxiliary identity for #dV3-lapse-cancellation (arXiv v1 L.1852--1794):
the full second Leibniz expansion of the lapse wave source, retaining all
four source terms and commuting scalar jets on the actual carrier. -/
theorem lapseThird_source {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D
      (fun q => (Λ/2)*Ω2 q - partialU D φ q * partialV D φ q)) p =
      (Λ/2)*partialV D (partialV D Ω2) p -
        partialU D (partialV D (partialV D φ)) p * partialV D φ p -
        2 * partialU D (partialV D φ) p * partialV D (partialV D φ) p -
        partialU D φ p * partialV D (partialV D (partialV D φ)) p := by
  have hpu : ContDiffOn ℝ 2 (partialU D φ) D := contDiffOn_partialU hs.2.2.2.2.1 hs.2.1
  have hpv : ContDiffOn ℝ 2 (partialV D φ) D := contDiffOn_partialV hs.2.2.2.2.1 hs.2.1
  have hcomm := Calc.iterate_partialV_partialU_comm hs.2.1 hcl 2 hs.2.2.2.2.1 hp
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] at hcomm
  rw [partialV2_sub hs.2.1 (contDiffOn_const.mul (hs.2.2.1.of_le (by norm_num)))
      (hpu.mul hpv) hp,
    partialV2_const_mul hs.2.1 (Λ/2) (hs.2.2.1.of_le (by norm_num)) hp,
    partialV2_mul hs.2.1 hpu hpv hp, hcomm,
    Calc.partialV_partialU_comm hs.2.1 hcl (hs.2.2.2.2.1.of_le (by norm_num)) hp]
  ring

/-- Auxiliary literal decomposition for #dV3-lapse-cancellation (paper
L.1793--1794). The singular scalar contribution has exactly the reversed
integration orientation in the source; the other three terms remain together. -/
theorem lapseThird_decomposed_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 4 Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) (hua : u ≤ a)
    (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D) :
    let l := fun q => Real.log (Ω2 q)
    partialV D (partialV D (partialV D l)) (u,V) =
      partialV D (partialV D (partialV D l)) (a,V) +
      (∫ t in u..a, partialU D φ (t,V) * partialV D (partialV D (partialV D φ)) (t,V)) +
      ∫ t in a..u, (Λ/2)*partialV D (partialV D Ω2) (t,V) -
        partialU D (partialV D (partialV D φ)) (t,V) * partialV D φ (t,V) -
        2 * partialU D (partialV D φ) (t,V) * partialV D (partialV D φ) (t,V) := by
  intro l
  have hs3 : IsDoubleNullSolution 3 Λ D Ω2 r φ :=
    ⟨by norm_num, hs.2.1, hs.2.2.1.of_le (by norm_num), hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num), hs.2.2.2.2.2⟩
  have hcont := hs.2.2.2.2.1
  have hU := contDiffOn_partialU (n := 3) hcont hs.2.1
  have hV := contDiffOn_partialV (n := 3) hcont hs.2.1
  have hVV := contDiffOn_partialV (n := 2) hV hs.2.1
  have hVVV := contDiffOn_partialV (n := 1) hVV hs.2.1
  have hUV := contDiffOn_partialU (n := 2) hV hs.2.1
  have hUVV := contDiffOn_partialU (n := 1) hVV hs.2.1
  have hOVV := contDiffOn_partialV (n := 2) (contDiffOn_partialV (n := 3) hs.2.2.1 hs.2.1) hs.2.1
  have hscalar : IntervalIntegrable (fun t => partialU D φ (t,V) *
      partialV D (partialV D (partialV D φ)) (t,V)) volume a u := by
    apply ContinuousOn.intervalIntegrable
    apply ((hU.continuousOn.mul hVVV.continuousOn).comp (by fun_prop :
      ContinuousOn (fun t : ℝ => (t,V)) (uIcc a u)) _)
    intro t ht
    exact hseg t (by simpa only [uIcc_of_ge hua] using ht)
  have hrest : IntervalIntegrable (fun t => (Λ/2)*partialV D (partialV D Ω2) (t,V) -
      partialU D (partialV D (partialV D φ)) (t,V) * partialV D φ (t,V) -
      2 * partialU D (partialV D φ) (t,V) * partialV D (partialV D φ) (t,V)) volume a u := by
    apply ContinuousOn.intervalIntegrable
    apply (((hOVV.continuousOn.const_mul (Λ/2)).sub (hUVV.continuousOn.mul hV.continuousOn)).sub
      ((hUV.continuousOn.const_mul 2).mul hVV.continuousOn)).comp
      (by fun_prop : ContinuousOn (fun t : ℝ => (t,V)) (uIcc a u))
    intro t ht
    exact hseg t (by simpa only [uIcc_of_ge hua] using ht)
  rw [lapseThird_integral hs hcl hua hseg]
  have he : (∫ t in a..u, partialV D (partialV D
      (fun q => (Λ/2)*Ω2 q - partialU D φ q * partialV D φ q)) (t,V)) =
      ∫ t in a..u, ((Λ/2)*partialV D (partialV D Ω2) (t,V) -
        partialU D (partialV D (partialV D φ)) (t,V) * partialV D φ (t,V) -
        2 * partialU D (partialV D φ) (t,V) * partialV D (partialV D φ) (t,V)) -
        partialU D φ (t,V) * partialV D (partialV D (partialV D φ)) (t,V) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_ge hua] at ht
    dsimp only
    exact lapseThird_source hs3 hcl (hseg t ht)
  rw [he, intervalIntegral.integral_sub hrest hscalar]
  have hrev : (∫ t in a..u, partialU D φ (t,V) * partialV D (partialV D (partialV D φ)) (t,V)) =
      -(∫ t in u..a, partialU D φ (t,V) * partialV D (partialV D (partialV D φ)) (t,V)) :=
    intervalIntegral.integral_symm u a
  rw [hrev]
  dsimp only [l]
  ring

end CriticalCollapse.RiiOwnerC
