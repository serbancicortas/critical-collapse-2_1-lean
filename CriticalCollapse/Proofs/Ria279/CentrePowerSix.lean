module

public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt LocRi191

/-- Graph node P:main-proposition-region-i#c3-phi-estimates,
centre interpretation (arXiv v1 L.1177–1181,L1204): integrating a vanishing
outgoing jet improves its local gap power by one. -/
theorem centrePower_step6 {D : Set (ℝ × ℝ)} {u v A : ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hsub : centreTriangle u v ⊆ D) (n : ℕ) (hA : 0 ≤ A)
    (hz : ∀ t ∈ Icc u v, f (t,t) = 0)
    (hb : ∀ q ∈ centreTriangle u v, |partialV D f q| ≤ A*(q.2-q.1)^n) :
    ∀ q ∈ centreTriangle u v, |f q| ≤ A*(q.2-q.1)^(n+1) := by
  intro q hq
  have hseg (s : ℝ) (hs : s ∈ Icc q.1 q.2) : (q.1,s) ∈ D :=
    hsub ⟨hq.1,hs.1,hs.2.trans hq.2.2⟩
  have hi := Gt18p.integral_partialV hq.2.1 hD hf hseg
  rw [hz q.1 ⟨hq.1,hq.2.1.trans hq.2.2⟩,sub_zero] at hi
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := q.1) (b := q.2) (f := fun s => partialV D f (q.1,s)) (C := A*(q.2-q.1)^n) (by
      intro s hs
      rw [uIoc_of_le hq.2.1] at hs
      have hbq := hb (q.1,s) ⟨hq.1,hs.1.le,hs.2.trans hq.2.2⟩
      have hm := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hs.1.le) (show s-q.1 ≤ q.2-q.1 by linarith only [hs.2]) n) hA
      exact (show ‖partialV D f (q.1,s)‖ ≤ A*(s-q.1)^n by simpa only [Real.norm_eq_abs] using hbq).trans hm)
  rw [hi,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hq.2.1)] at hh
  simpa only [pow_succ,mul_assoc] using hh

/-- Graph node P:main-proposition-region-i#c3-phi-estimates,
centre interpretation (arXiv v1 L.1177–1181,L1204): source C4 regularity
and the vanishing scalar 3-jet give uniform local gap powers 4,3,2,1. -/
theorem centrePower_four6 {D : Set (ℝ × ℝ)} {u v : ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 4 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hz : ∀ t ∈ Icc u v, f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialV D f) (t,t) = 0 ∧
      partialV D (partialV D (partialV D f)) (t,t) = 0) :
    ∃ A ≥ 0, ∀ q ∈ centreTriangle u v,
      |f q| ≤ A*(q.2-q.1)^4 ∧ |partialV D f q| ≤ A*(q.2-q.1)^3 ∧
      |partialV D (partialV D f) q| ≤ A*(q.2-q.1)^2 ∧
      |partialV D (partialV D (partialV D f)) q| ≤ A*(q.2-q.1) := by
  have hv3 := contDiffOn_partialV (n := 3) hf hD
  have hvv2 := contDiffOn_partialV (n := 2) hv3 hD
  have hvvv1 := contDiffOn_partialV (n := 1) hvv2 hD
  have hc := (contDiffOn_partialV (n := 0) hvvv1 hD).continuousOn.mono hsub
  obtain ⟨M,hM⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn hc
  let A := |M|+1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have htop (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      |partialV D (partialV D (partialV D (partialV D f))) q| ≤ A*(q.2-q.1)^0 := by
    have hh := hM q hq
    rw [Real.norm_eq_abs] at hh
    simpa only [pow_zero,mul_one] using hh.trans (show M ≤ A by dsimp only [A]; linarith only [le_abs_self M])
  have h3 := centrePower_step6 hD hvvv1 hsub 0 hA (fun t ht => (hz t ht).2.2.2) htop
  have h2 := centrePower_step6 hD (hvv2.of_le (by norm_num)) hsub 1 hA (fun t ht => (hz t ht).2.2.1)
    (by simpa only [Nat.zero_add,pow_one] using h3)
  have h1 := centrePower_step6 hD (hv3.of_le (by norm_num)) hsub 2 hA (fun t ht => (hz t ht).2.1) h2
  have h0 := centrePower_step6 hD (hf.of_le (by norm_num)) hsub 3 hA (fun t ht => (hz t ht).1) h1
  exact ⟨A,hA,fun q hq => ⟨h0 q hq,h1 q hq,h2 q hq,by simpa only [Nat.zero_add,pow_one] using h3 q hq⟩⟩

end CriticalCollapse.Ria279
