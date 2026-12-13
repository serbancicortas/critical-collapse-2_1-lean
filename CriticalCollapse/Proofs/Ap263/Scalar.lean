module

public import CriticalCollapse.Proofs.Ap263.Calculus

@[expose] public section
namespace CriticalCollapse.Ap263
open Set DoubleNull Geom Geom2

/-- Graph node GT-CONT-AP: scalar ray integration
with the radius bound gives the second two-dimensional Gronwall inequality. -/
theorem scalarIntegral {k : ℕ} {Λ r₀ Cr CZ : ℝ} {D S Z : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hSD : S ⊆ D) (hacc : D ⊆ closure (interior D)) (hr₀ : 0 < r₀)
    (hr : ∀ p ∈ S \ Z, r₀ ≤ r p)
    (hCr : ∀ p ∈ S, |partialU D r p| + |partialV D r p| ≤ Cr)
    (hCZ : ∀ p ∈ S ∩ closure Z, |φ p| + |partialU D φ p| + |partialV D φ p| ≤ CZ)
    {q : ℝ × ℝ} (hu : q.1 ≤ uZ Z q) (hv : xiZ Z q ≤ q.2)
    (heu : (uZ Z q,q.2) ∈ S ∩ closure Z) (hev : (q.1,xiZ Z q) ∈ S ∩ closure Z)
    (hru : ∀ t ∈ Icc q.1 (uZ Z q), (t,q.2) ∈ S)
    (hrv : ∀ t ∈ Icc (xiZ Z q) q.2, (q.1,t) ∈ S)
    (hnu : ∀ t ∈ Ioo q.1 (uZ Z q), (t,q.2) ∉ Z)
    (hnv : ∀ t ∈ Ioo (xiZ Z q) q.2, (q.1,t) ∉ Z) :
    let w := fun p => |partialU D φ p| + |partialV D φ p|
    w q ≤ 2 * CZ + (Cr / (2 * r₀)) * (∫ t in q.1..uZ Z q, w (t,q.2)) +
      (Cr / (2 * r₀)) * ∫ t in xiZ Z q..q.2, w (q.1,t) := by
  intro w
  have hf : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have cu := (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.mono hSD
  have cv := (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.mono hSD
  have cw : ContinuousOn w S := cu.abs.add cv.abs
  obtain ⟨_,b1,b2⟩ := rayBounds hSD hs.2.1 hacc hf (cw.const_mul (Cr/(2*r₀))) cv.abs
    (fun p hp => scalarMixed_le hs (hSD hp.1) hr₀ (hr p hp) (hCr p hp.1))
    (fun _ _ => le_rfl) hCZ hu hv heu hev hru hrv hnu hnv
  simp only [intervalIntegral.integral_const_mul] at b1 b2
  dsimp [w] at b1 b2 ⊢
  linarith

/-- Graph node GT-CONT-AP (393): integrating a uniform
first xi derivative bound along the stopped ray gives the field value bound. -/
theorem valueBound {D S Z : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {CZ B Δ : ℝ}
    (hSD : S ⊆ D) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hB : 0 ≤ B) (hder : ∀ p ∈ S, |partialV D f p| ≤ B)
    {q : ℝ × ℝ} (hv : xiZ Z q ≤ q.2) (hlen : q.2 - xiZ Z q ≤ Δ)
    (hval : |f (q.1,xiZ Z q)| ≤ CZ)
    (hray : ∀ t ∈ Icc (xiZ Z q) q.2, (q.1,t) ∈ S) :
    |f q| ≤ CZ + Δ * B := by
  have cv : ContinuousOn (partialV D f) D :=
    (contDiffOn_partialV (n := 0) hf hD).continuousOn
  have hd : ∀ t ∈ Icc (xiZ Z q) q.2,
      HasDerivWithinAt (fun t => f (q.1,t)) (partialV D f (q.1,t))
        (Icc (xiZ Z q) q.2) t := by
    intro t ht
    exact sliceV (hf.differentiableOn (by norm_num) _ (hSD (hray t ht)))
      (fun t ht => hSD (hray t ht))
  have hi := abs_sub_le_integral hv hd
    (cv.comp (by fun_prop) (fun t ht => hSD (hray t ht))) continuousOn_const
    (fun t ht => hder _ (hray t (Ioo_subset_Icc_self ht)))
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hi
  have ht : |f q| ≤ |f q - f (q.1,xiZ Z q)| + |f (q.1,xiZ Z q)| := by
    simpa using abs_sub_le (f q) (f (q.1,xiZ Z q)) 0
  have hm := mul_le_mul_of_nonneg_right hlen hB
  linarith

end CriticalCollapse.Ap263
