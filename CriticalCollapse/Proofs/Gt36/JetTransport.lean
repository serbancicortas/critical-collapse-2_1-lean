module

public import CriticalCollapse.Proofs.GGGou2.Identities
public import CriticalCollapse.Proofs.Ode4.BN08JetTransport

@[expose] public section

namespace CriticalCollapse.Gt36

open Set Calc Ode4

/-- Graph node GT-20, differentiated-system sources
: away from the centre, a C^k frozen
solution has C^(k-1) scalar/log-lapse mixed forcing and C^k radius
forcing. This is the all-order version of the landed BN-08 source lemma. -/
theorem gt20_sources {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hrpos : ∀ p ∈ D, 0 < r p) :
    ContDiffOn ℝ (k - 1 : ℕ) (bn08PhiSource D r φ) D ∧
    ContDiffOn ℝ (k - 1 : ℕ) (bn08LogSource Λ D Ω2 φ) D ∧
    ContDiffOn ℝ k (bn08RadiusSource Λ Ω2 r) D ∧
    EqOn (partialU D (partialV D φ)) (bn08PhiSource D r φ) D ∧
    EqOn (partialU D (partialV D (fun p => Real.log (Ω2 p)))) (bn08LogSource Λ D Ω2 φ) D ∧
    EqOn (partialU D (partialV D r)) (bn08RadiusSource Λ Ω2 r) D := by
  obtain ⟨hk, hD, hΩ, hr, hφ, hΩpos, heqs⟩ := hsol
  have hφ' : ContDiffOn ℝ (k - 1 + 1 : ℕ) φ D := hφ.of_le (by norm_cast; omega)
  have hr' : ContDiffOn ℝ (k - 1 + 1 : ℕ) r D := hr.of_le (by norm_cast; omega)
  have hP := contDiffOn_partialU hD hφ'
  have hQ := contDiffOn_partialV hD hφ'
  have hA := contDiffOn_partialU hD hr'
  have hB := contDiffOn_partialV hD hr'
  have hΩ' : ContDiffOn ℝ (k - 1 : ℕ) Ω2 D := hΩ.of_le (by norm_cast; omega)
  have hr₀ : ContDiffOn ℝ (k - 1 : ℕ) r D := hr.of_le (by norm_cast; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hA.mul hQ).add (hB.mul hP)).neg.div (contDiffOn_const.mul hr₀)
      (fun p hp => mul_ne_zero (by norm_num) (hrpos p hp).ne')
  · exact (hP.neg.mul hQ).add ((contDiffOn_const.mul hΩ').div_const 2)
  · exact ((contDiffOn_const.mul hΩ).mul (hr.of_le (by norm_cast; omega))).div_const 2
  · intro p hp
    have hw := (heqs p hp).1
    dsimp [bn08PhiSource]
    apply (eq_div_iff (mul_ne_zero (by norm_num) (hrpos p hp).ne')).mpr
    linear_combination hw
  · intro p hp
    have hw := (heqs p hp).2.2.1
    dsimp [bn08LogSource]
    linarith
  · intro p hp
    have hw := (heqs p hp).2.1
    dsimp [bn08RadiusSource]
    linarith

/-- Graph node GT-20, highest-order transport existence
: on any positive-radius rectangle in a
side domain, every pure normal jet through the source order has its
actual tangential derivative, including the top jet that is only
continuous a priori. The asymmetric Schwarz gain comes from landed
GG-GOU, and no C^(k+1) assumption on the scalar or lapse is introduced. -/
theorem gt20_all_order_transport {I J : Set ℝ} {k : ℕ} {Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) :
    (∀ n : ℕ, n + 1 ≤ k → ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun v => ((partialU (I ×ˢ J))^[n + 1] φ) (p.1, v))
        (((partialU (I ×ˢ J))^[n] (bn08PhiSource (I ×ˢ J) r φ)) p) J p.2 ∧
      HasDerivWithinAt (fun v => ((partialU (I ×ˢ J))^[n + 1] (fun q => Real.log (Ω2 q))) (p.1, v))
        (((partialU (I ×ˢ J))^[n] (bn08LogSource Λ (I ×ˢ J) Ω2 φ)) p) J p.2) ∧
    (∀ n : ℕ, n + 1 ≤ k + 1 → ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun v => ((partialU (I ×ˢ J))^[n + 1] r) (p.1, v))
        (((partialU (I ×ˢ J))^[n] (bn08RadiusSource Λ Ω2 r)) p) J p.2) := by
  let D := I ×ˢ J
  obtain ⟨hF, hG, hH, heφ, heω, her⟩ := gt20_sources hsol hrpos
  have hD := hsol.2.1
  have hcl := (bn08_rectangle_calculus hI hJ hIn hJn).2
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hsol.1)
  have hω : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D := hω.of_le (by exact_mod_cast hsol.1)
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le
    (by exact_mod_cast (show 2 ≤ k + 1 by have := hsol.1; omega))
  have base {f H : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
      (he : EqOn (partialU D (partialV D f)) H D) :
      ∀ p ∈ D, HasDerivWithinAt (fun v => partialU D f (p.1, v)) (H p) J p.2 := by
    intro p hp
    have hd := Calc.hasDerivWithinAt_slice_partialV hp.1
      ((contDiffOn_partialU hD hf).differentiableOn one_ne_zero p hp)
    have hm := partialV_partialU_comm hD hcl hf hp
    rw [hm, he hp] at hd
    exact hd
  constructor
  · intro n hn p hp
    exact ⟨GGGou2.pureU_mixed_derivative hI hJ hIn hD n
      (hsol.2.2.2.2.1.of_le (by exact_mod_cast hn))
      (hF.of_le (by exact_mod_cast (show n ≤ k - 1 by omega))) (base hφ2 heφ) p hp,
      GGGou2.pureU_mixed_derivative hI hJ hIn hD n
      (hω.of_le (by exact_mod_cast hn))
      (hG.of_le (by exact_mod_cast (show n ≤ k - 1 by omega))) (base hω2 heω) p hp⟩
  · intro n hn p hp
    exact GGGou2.pureU_mixed_derivative hI hJ hIn hD n
      (hsol.2.2.2.1.of_le (by exact_mod_cast hn))
      (hH.of_le (by exact_mod_cast (show n ≤ k by omega))) (base hr2 her) p hp

end CriticalCollapse.Gt36
