module

public import CriticalCollapse.Proofs.Riasm275.MetricAngularLimit

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.815): subtracting
two scalar chart fields subtracts their actual second partials. -/
theorem cartesianSecond_sub_eval {E : Set (Fin 3 → ℝ)} {A B : (Fin 3 → ℝ) → ℝ}
    (hE : UniqueDiffOn ℝ E) (hA : DifferentiableOn ℝ A E) (hB : DifferentiableOn ℝ B E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (W Z : Fin 3 → ℝ)
    (hAZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ A E q Z) E p)
    (hBZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ B E q Z) E p) :
    fderivWithin ℝ (fun q => fderivWithin ℝ (fun z => A z-B z) E q Z) E p W =
      fderivWithin ℝ (fun q => fderivWithin ℝ A E q Z) E p W-
      fderivWithin ℝ (fun q => fderivWithin ℝ B E q Z) E p W := by
  have he : EqOn (fun q => fderivWithin ℝ (fun z => A z-B z) E q Z)
      (fun q => fderivWithin ℝ A E q Z-fderivWithin ℝ B E q Z) E := by
    intro q hq
    dsimp only
    rw [fderivWithin_fun_sub (hE _ hq) (hA _ hq) (hB _ hq)]
    rfl
  have H := (hAZ.hasFDerivWithinAt.fun_sub hBZ.hasFDerivWithinAt).congr he (he hp)
  rw [H.fderivWithin (hE _ hp)]
  rfl

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756):
subtracting the lapse and squared-radius residuals supplies the complete
joint angular second-jet limit from their proved radial residual limits. -/
theorem angularDifference_second_tendsto {E : Set (Fin 3 → ℝ)} {A B : (Fin 3 → ℝ) → ℝ} {t : ℝ}
    (hE : UniqueDiffOn ℝ E) (hA : DifferentiableOn ℝ A E) (hB : DifferentiableOn ℝ B E)
    (hAo : ∀ p ∈ E, cartesianRadius p ≠ 0 → ContDiffWithinAt ℝ 2 A E p)
    (hBo : ∀ p ∈ E, cartesianRadius p ≠ 0 → ContDiffWithinAt ℝ 2 B E p)
    (hA0 : Tendsto (fun p => A p/cartesianRadius p^2)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (hB0 : Tendsto (fun p => B p/cartesianRadius p^2)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (hA1 : ∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ A E p (Pi.single l 1)/cartesianRadius p)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (hB1 : ∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ B E p (Pi.single l 1)/cartesianRadius p)
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (hA2 : ∀ k l : Fin 3, Tendsto (fun p => fderivWithin ℝ
      (fun q => fderivWithin ℝ A E q (Pi.single l 1)) E p (Pi.single k 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0))
    (hB2 : ∀ k l : Fin 3, Tendsto (fun p => fderivWithin ℝ
      (fun q => fderivWithin ℝ B E q (Pi.single l 1)) E p (Pi.single k 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0)) (k l i j : Fin 3) :
    Tendsto (fun p => fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => (A z-B z)*radialProjection z (Pi.single i 1)*radialProjection z (Pi.single j 1))
      E q (Pi.single l 1)) E p (Pi.single k 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  apply angularProduct_second_tendsto_zero hE (hA.fun_sub hB)
    (fun p hp h0 => (hAo p hp h0).sub (hBo p hp h0)) (k := k) (l := l) (i := i) (j := j)
  · have H := hA0.sub hB0
    simp only [sub_zero] at H
    convert H using 1
    funext p
    ring
  · intro z
    have H := (hA1 z).sub (hB1 z)
    simp only [sub_zero] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    rw [fderivWithin_fun_sub (hE _ hp.1) (hA _ hp.1) (hB _ hp.1)]
    simp
    ring
  · intro w z
    have H := (hA2 w z).sub (hB2 w z)
    simp only [sub_zero] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hdA : DifferentiableWithinAt ℝ
        (fun q => fderivWithin ℝ A E q (Pi.single z 1)) E p :=
      ((hAo p hp.1 hp.2).fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
        (by norm_num) hp.1).differentiableWithinAt one_ne_zero
    have hdB : DifferentiableWithinAt ℝ
        (fun q => fderivWithin ℝ B E q (Pi.single z 1)) E p :=
      ((hBo p hp.1 hp.2).fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
        (by norm_num) hp.1).differentiableWithinAt one_ne_zero
    exact (cartesianSecond_sub_eval hE hA hB hp.1 (Pi.single w 1) (Pi.single z 1) hdA hdB).symm

end CriticalCollapse.Riasm275.MetricBridge
