module

public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory DoubleNull

/-- Graph nodes RII-DUPHI and P:main-proposition-region-ii#dV-phi-first-derivatives
(RII-MAIN-GAPS (5.1), arXiv v1 L.1747–1755): the outgoing weighted wave equation,
with every derivative taken within the solution domain. This is an analytic helper;
its radius premise is supplied by RII-C0B in the graph application. -/
theorem weightedWave_partialU {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 < r p) :
    partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p =
      -(partialV D r p * partialU D φ p / (2 * Real.sqrt (r p))) := by
  have hdr := (hsol.2.2.2.1.differentiableOn (by norm_num)) p hp
  have hdφ := differentiableWithinAt_partialV hsol.2.2.2.2.1 hsol.2.1 hp
  have hs := hdr.hasFDerivWithinAt.sqrt hr.ne'
  have hds := hs.differentiableWithinAt
  have hsu : partialU D (fun q => Real.sqrt (r q)) p =
      partialU D r p / (2 * Real.sqrt (r p)) := by
    rw [partialU_eq_of_hasFDerivWithinAt hs (hsol.2.1 p hp)]
    simp [partialU, div_eq_mul_inv, mul_comm]
  rw [partialU_mul (hsol.2.1 p hp) hds hdφ, hsu]
  have hw := (hsol.2.2.2.2.2.2 p hp).1
  have hs0 : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hsq := Real.sq_sqrt hr.le
  rw [← neg_div]
  apply (eq_div_iff (mul_ne_zero (by norm_num) hs0)).2
  field_simp
  rw [← hsq] at hw
  nlinarith only [hw]

/-- Graph node RII-DUPHI (RII-MAIN-GAPS (5.1), L.186–201): the incoming
weighted wave equation. At a one-sided boundary, the mixed partials commute
because the point is accumulated by the interior of the solution domain. -/
theorem weightedWave_partialV {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) (hr : 0 < r p) :
    partialV D (fun q => Real.sqrt (r q) * partialU D φ q) p =
      -(partialU D r p * partialV D φ p / (2 * Real.sqrt (r p))) := by
  have hdr := (hsol.2.2.2.1.differentiableOn (by norm_num)) p hp
  have hdφ := differentiableWithinAt_partialU hsol.2.2.2.2.1 hsol.2.1 hp
  have hs := hdr.hasFDerivWithinAt.sqrt hr.ne'
  have hds := hs.differentiableWithinAt
  have hsv : partialV D (fun q => Real.sqrt (r q)) p =
      partialV D r p / (2 * Real.sqrt (r p)) := by
    rw [partialV_eq_of_hasFDerivWithinAt hs (hsol.2.1 p hp)]
    simp [partialV, div_eq_mul_inv, mul_comm]
  rw [partialV_mul (hsol.2.1 p hp) hds hdφ, hsv,
    ← partialU_partialV_comm hsol.2.2.2.2.1 hsol.2.1 hp hpi]
  have hw := (hsol.2.2.2.2.2.2 p hp).1
  have hs0 : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hsq := Real.sq_sqrt hr.le
  rw [← neg_div]
  apply (eq_div_iff (mul_ne_zero (by norm_num) hs0)).2
  field_simp
  rw [← hsq] at hw
  nlinarith only [hw]

/-- Graph node P:main-proposition-region-ii#dV-phi-first-derivatives
(arXiv v1 L.1752–1755): the literal integral formula on a horizontal source segment.
The segment may touch the boundary of D; no ambient differentiability is assumed.
This helper leaves the source-domain and radius bounds to its graph adapter. -/
theorem weightedWave_integral {Λ u a V : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hua : u ≤ a) (hseg : ∀ t ∈ Icc u a, (t, V) ∈ D)
    (hr : ∀ t ∈ Icc u a, 0 < r (t, V)) :
    Real.sqrt (r (u, V)) * partialV D φ (u, V) =
      Real.sqrt (r (a, V)) * partialV D φ (a, V) -
        ∫ t in a..u, (1 / (2 * Real.sqrt (r (t, V)))) *
          partialV D r (t, V) * partialU D φ (t, V) := by
  let F : ℝ × ℝ → ℝ := fun q => Real.sqrt (r q) * partialV D φ q
  let g : ℝ → ℝ := fun t => (1 / (2 * Real.sqrt (r (t, V)))) *
    partialV D r (t, V) * partialU D φ (t, V)
  have hc : ContinuousOn (fun t : ℝ => (t, V)) (Icc u a) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hrc := hsol.2.2.2.1.continuousOn.comp hc hseg
  have hφv : ContDiffOn ℝ 1 (partialV D φ) D :=
    contDiffOn_partialV hsol.2.2.2.2.1 hsol.2.1
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  have hφu : ContDiffOn ℝ 1 (partialU D φ) D :=
    contDiffOn_partialU hsol.2.2.2.2.1 hsol.2.1
  have hF : ContinuousOn (fun t => F (t, V)) (Icc u a) :=
    hrc.sqrt.mul (hφv.continuousOn.comp hc hseg)
  have hg : ContinuousOn g (Icc u a) :=
    ((continuousOn_const.div (hrc.sqrt.const_mul 2)
      (fun t ht => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hr t ht)).ne')).mul
      (hrv.continuousOn.comp hc hseg)).mul (hφu.continuousOn.comp hc hseg)
  have hd : ∀ t ∈ Ioo u a, HasDerivAt (fun s => F (s, V)) (-g t) t := by
    intro t ht
    have ht' : t ∈ Icc u a := ⟨ht.1.le, ht.2.le⟩
    have hp := hseg t ht'
    have hdr := (hsol.2.2.2.1.differentiableOn (by norm_num)) (t, V) hp
    have hdF : DifferentiableWithinAt ℝ F D (t, V) := (hdr.hasFDerivWithinAt.sqrt (hr t ht').ne').differentiableWithinAt.mul
      (hφv.differentiableOn (by norm_num) (t, V) hp)
    have hline : HasDerivWithinAt (fun s : ℝ => F (s, V))
        (partialU D F (t, V)) (Icc u a) t := by
      have hh := hdF.hasFDerivWithinAt.comp_hasDerivWithinAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t V)).hasDerivWithinAt hseg
      convert! hh using 1
    rw [weightedWave_partialU hsol hp (hr t ht')] at hline
    convert hline.hasDerivAt (Icc_mem_nhds ht.1 ht.2) using 1
    dsimp [g]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hua hF hd
    (hg.neg.intervalIntegrable_of_Icc hua)
  rw [intervalIntegral.integral_neg] at hFTC
  rw [intervalIntegral.integral_symm]
  dsimp [F] at hFTC
  dsimp [g] at hFTC
  linarith

end CriticalCollapse.RiiOwnerB
