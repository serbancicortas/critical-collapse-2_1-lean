module

public import CriticalCollapse.Proofs.Alg30.RR63DC2J0

@[expose] public section

namespace CriticalCollapse.J0c

open Set Filter
open scoped Topology

/-- Graph node RR-63-DC2-J0: a vanishing differentiable
factor times a continuous factor has a derivative without differentiating the latter. -/
theorem hasDerivWithinAt_mul_zero {f g : ℝ → ℝ} {S : Set ℝ} {x f' : ℝ}
    (hf : HasDerivWithinAt f f' S x) (hz : f x = 0)
    (hg : ContinuousWithinAt g S x) :
    HasDerivWithinAt (fun t => f t * g t) (f' * g x) S x := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  have hg' : Tendsto g (𝓝[S \ {x}] x) (𝓝 (g x)) :=
    hg.mono (sdiff_subset)
  convert hf.mul hg' using 1
  funext t
  simp only [slope_def_field, hz, zero_mul, sub_zero]
  ring

/-- Graph node RR-63-DC2-J0: restriction of the frozen
v partial to a vertical segment gives its one-sided ordinary derivative. -/
theorem hasDerivWithinAt_vertical {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {s h : ℝ} (hF : DifferentiableWithinAt ℝ F D (s, s))
    (hmaps : MapsTo (fun t : ℝ => (s, s + t)) (Icc 0 h) D) :
    HasDerivWithinAt (fun t : ℝ => F (s, s + t))
      (partialV D F (s, s)) (Icc 0 h) 0 := by
  have hv : HasDerivWithinAt (fun t : ℝ => (s, s + t)) (0, 1) (Icc 0 h) 0 :=
    by simpa using ((hasDerivAt_const 0 s).prodMk
      ((hasDerivAt_const 0 s).add (hasDerivAt_id 0))).hasDerivWithinAt
  have hF' : DifferentiableWithinAt ℝ F D (s, s + 0) := by simpa using hF
  convert hF'.hasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun t : ℝ => (s, s + t)) 0 hv hmaps using 1 <;>
    simp only [Function.comp_def, add_zero, partialV]

/-- Graph node RR-63-DC2-J0: derivative of a diagonal
trace, expressed using the two frozen null partials. -/
theorem hasDerivWithinAt_diagonal {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {S : Set ℝ} {s : ℝ} (hF : DifferentiableWithinAt ℝ F D (s, s))
    (hmaps : MapsTo (fun t : ℝ => (t, t)) S D) :
    HasDerivWithinAt (fun t : ℝ => F (t, t))
      (partialU D F (s, s) + partialV D F (s, s)) S s := by
  have hv : HasDerivWithinAt (fun t : ℝ => (t, t)) (1, 1) S s :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_id s)).hasDerivWithinAt
  have hh := hF.hasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun t : ℝ => (t, t)) s hv hmaps
  rw [CentreExt.clm_apply_pair] at hh
  simpa only [one_mul, Function.comp_def, partialU, partialV] using hh

/-- Graph node RR-63-DC2-J0: the transverse wave
identity gives the factor three using only C² regularity and the radius jets. -/
theorem rr63Dc2J0_transverse
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {s h : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hφ : ContDiffOn ℝ 2 φ D) (hp : (s, s) ∈ D) (hh : 0 < h)
    (hmaps : MapsTo (fun t : ℝ => (s, s + t)) (Icc 0 h) D)
    (hr0 : r (s, s) = 0) (hru : partialU D r (s, s) = -1 / 2)
    (hrv : partialV D r (s, s) = 1 / 2)
    (hrvu : partialV D (partialU D r) (s, s) = 0)
    (hrvv : partialV D (partialV D r) (s, s) = 0)
    (hwave : ∀ t ∈ Icc 0 h,
      2 * r (s, s + t) * partialU D (partialV D φ) (s, s + t) =
      -(partialU D r (s, s + t) * partialV D φ (s, s + t)) -
        partialV D r (s, s + t) * partialU D φ (s, s + t)) :
    partialV D (partialV D φ) (s, s) =
      2 * partialU D (partialV D φ) (s, s) +
        partialV D (partialU D φ) (s, s) := by
  have dr := hasDerivWithinAt_vertical
    (DoubleNull.differentiableWithinAt_of_contDiffOn hr (by norm_num) hp) hmaps
  have dru := hasDerivWithinAt_vertical
    (DoubleNull.differentiableWithinAt_partialU hr hD hp) hmaps
  have drv := hasDerivWithinAt_vertical
    (DoubleNull.differentiableWithinAt_partialV hr hD hp) hmaps
  have dφu := hasDerivWithinAt_vertical
    (DoubleNull.differentiableWithinAt_partialU hφ hD hp) hmaps
  have dφv := hasDerivWithinAt_vertical
    (DoubleNull.differentiableWithinAt_partialV hφ hD hp) hmaps
  have hφv : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) (hφ.of_le (by norm_num)) hD
  have hc : ContinuousOn (partialU D (partialV D φ)) D :=
    (DoubleNull.contDiffOn_partialU (n := 0) (hφv.of_le (by norm_num)) hD).continuousOn
  have hm : ContinuousWithinAt (fun t : ℝ => partialU D (partialV D φ) (s, s + t))
      (Icc 0 h) 0 := by
    have hpath : ContinuousWithinAt (fun t : ℝ => (s, s + t)) (Icc 0 h) 0 := by
      fun_prop
    have hmc : ContinuousWithinAt (partialU D (partialV D φ)) D (s, s + 0) := by
      simpa only [add_zero] using hc (s, s) hp
    exact hmc.comp (f := fun t : ℝ => (s, s + t)) hpath hmaps
  have dl := (hasDerivWithinAt_mul_zero dr (by simpa using hr0) hm).const_mul 2
  simp only [add_zero] at dl
  have dl' : HasDerivWithinAt
      (fun t : ℝ => -(partialU D r (s, s + t) * partialV D φ (s, s + t)) -
        partialV D r (s, s + t) * partialU D φ (s, s + t))
      (2 * (partialV D r (s, s) * partialU D (partialV D φ) (s, s))) (Icc 0 h) 0 := by
    apply dl.congr
    · intro t ht
      simpa [mul_assoc] using (hwave t ht).symm
    · simpa [mul_assoc] using (hwave 0 ⟨le_rfl, hh.le⟩).symm
  have deq := (uniqueDiffOn_Icc hh 0 ⟨le_rfl, hh.le⟩).eq_deriv _ dl'
    ((dru.mul dφv).neg.sub (drv.mul dφu))
  simp only [add_zero] at deq
  simp only [hru, hrv, hrvu, hrvv, zero_mul, zero_add] at deq
  nlinarith

end CriticalCollapse.J0c
