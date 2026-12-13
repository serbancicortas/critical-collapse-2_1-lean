module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeChain

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set DoubleNull Loc4b

/-- Graph node CTX-PERS#step0: the
second derivative chain rule and the source first/second jet bounds
give a uniform second jet bound after a diagonal normalization. This
is the reusable calculus step before inserting the development's (K)
and P1 estimates. -/
theorem ctxPersStep0_pullback_second_bound
    {D E : Set (ℝ × ℝ)} {I : Set ℝ} {g : ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} {K G : ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hI : UniqueDiffOn ℝ I) (hK : 1 ≤ K) (hG : 0 ≤ G)
    (hcoord : ∀ p ∈ E, p.1 ∈ I ∧ p.2 ∈ I)
    (hmap : MapsTo (fun p : ℝ × ℝ => (g p.1,g p.2)) E D)
    (hg : ContDiffOn ℝ 2 g I) (hf : ContDiffOn ℝ 2 f D)
    (hg1 : ∀ y ∈ I, |derivWithin g I y| ≤ K / 2)
    (hg2 : ∀ y ∈ I, |iteratedDerivWithin 2 g I y| ≤ G * K ^ 3 / 4)
    (hf1 : ∀ c : Bool, ∀ q ∈ D, |pd D c f q| ≤ K)
    (hf2 : ∀ b c : Bool, ∀ q ∈ D, |pd D b (pd D c f) q| ≤ G)
    (b c : Bool) {p : ℝ × ℝ} (hp : p ∈ E) :
    |pd E b (pd E c (fun q => f (g q.1,g q.2))) p| ≤ G * K ^ 4 := by
  have hq := hmap hp
  have hcI : nullCoord c p ∈ I := by
    cases c
    · simpa [nullCoord] using (hcoord p hp).2
    · simpa [nullCoord] using (hcoord p hp).1
  have hbI : nullCoord b p ∈ I := by
    cases b
    · simpa [nullCoord] using (hcoord p hp).2
    · simpa [nullCoord] using (hcoord p hp).1
  have hI1 := hg1 (nullCoord c p) hcI
  have hI2 := hg1 (nullCoord b p) hbI
  have hI3 := hg2 (nullCoord c p) hcI
  have hF1 := hf1 c _ hq
  have hF2 := hf2 b c _ hq
  have hdiag : |if b = c then iteratedDerivWithin 2 g I (nullCoord c p) else 0| ≤ G*K^3/4 := by
    by_cases he : b = c
    · simpa [he] using hI3
    · simp [he]
      positivity
  rw [ctxPersStep0_local_pd_pullback_two hD hE hI hcoord hmap hg hf b c hp]
  have hleft : |(if b = c then iteratedDerivWithin 2 g I (nullCoord c p) else 0) *
      pd D c f (g p.1,g p.2)| ≤ (G*K^3/4)*K := by
    rw [abs_mul]
    exact mul_le_mul hdiag hF1 (abs_nonneg _) (by positivity)
  have hright : |derivWithin g I (nullCoord c p) * derivWithin g I (nullCoord b p) *
      pd D b (pd D c f) (g p.1,g p.2)| ≤ (K/2)*(K/2)*G := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hI1 hI2 (abs_nonneg _) (by positivity)) hF2
      (abs_nonneg _) (by positivity)
  have hpow : K^2 ≤ K^4 := pow_le_pow_right₀ hK (by norm_num)
  have hpowG := mul_le_mul_of_nonneg_left hpow hG
  have hh := (abs_add_le _ _).trans (add_le_add hleft hright)
  nlinarith

end CriticalCollapse.CtxSmall2
