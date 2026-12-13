module

public import CriticalCollapse.Proofs.BnChainB.MixedSlices
public import CriticalCollapse.Proofs.BnChainB.ChartDomain

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5; GT-32), mixed transfer for
the literal paper-coordinate radius, scalar and log lapse of ONE solution.
The second solution, field identities and full logarithmic Jacobian are
derived from the incoming diffeomorphism. Both derivative domains remain
the original closed pieces, including their one-sided boundaries.
The source chart bound fixes the common constant before the solution. -/
theorem bncdCH_paper_mixed (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (Λ : ℝ) (I J J' : Set ℝ) (x xi : ℝ → ℝ)
      (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      I.OrdConnected → I.Nontrivial → IsIncrDiffeoOn 4 x xi J J' →
      D ⊆ I ×ˢ J' → IsDoubleNullSolution 3 Λ D Ω r φ →
      D ⊆ closure (interior D) →
      paperChartDomain I J x D ⊆ closure (interior (paperChartDomain I J x D)) →
      (∀ z ∈ J, K⁻¹ ≤ derivWithin x J z) →
      ∀ (s t : Set ℝ) (u : ℝ), UniqueDiffOn ℝ s → UniqueDiffOn ℝ t →
      (∀ z ∈ s, (u,z) ∈ paperChartDomain I J x D) →
      (∀ y ∈ t, (u,y) ∈ D) → MapsTo x s t →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ s,
        |iteratedDerivWithin j x s z| ≤ K) →
      (∀ j : ℕ, j ≤ 2 → ∀ y ∈ t,
        |partialU D (((partialV D)^[j]) r) (u,y)|+
        |partialU D (((partialV D)^[j]) φ) (u,y)|+
        |partialU D (((partialV D)^[j]) (fun p => Real.log (Ω p))) (u,y)| ≤ M) →
      ∀ j : ℕ, j ≤ 2 → ∀ z ∈ s,
        |partialU (paperChartDomain I J x D)
          (((partialV (paperChartDomain I J x D))^[j]) (paperChartField x r)) (u,z)|+
        |partialU (paperChartDomain I J x D)
          (((partialV (paperChartDomain I J x D))^[j]) (paperChartField x φ)) (u,z)|+
        |partialU (paperChartDomain I J x D)
          (((partialV (paperChartDomain I J x D))^[j])
            (fun p => Real.log (paperChartLapse J x Ω p))) (u,z)| ≤ C := by
  obtain ⟨C,hC,htransfer⟩ := bncdCH_ambient_mixed_transfer K M hK hM
  refine ⟨3*C,by positivity,?_⟩
  intro Λ I J J' x xi D Ω r φ hI hIn hx hsub hsol hcl hclp hlo
    s t u hs ht hline hlines hm hxB hsource j hj z hz
  let P := paperChartDomain I J x D
  have R := bn05_chart_from_diffeo hI hIn hx hsub
  have hpaper := bn05_paper_representation R hsol
  have hlog : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hlogp : ContDiffOn ℝ 3 (fun p => Real.log (paperChartLapse J x Ω p)) P :=
    hpaper.2.2.1.log (fun p hp => (hpaper.2.2.2.2.2.1 p hp).ne')
  have hproj : MapsTo Prod.snd P J := fun p hp => (R.sub hp).2
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1,x p.2)) P D := fun p hp => hp.2
  have hSJ : s ⊆ J := fun y hy => hproj (hline y hy)
  have hidlog : EqOn (fun p => Real.log (paperChartLapse J x Ω p))
      (fun p => Real.log (Ω (p.1,x p.2))+Real.log (derivWithin x J p.2)) P := by
    intro p hp
    exact Real.log_mul (hsol.2.2.2.2.2.1 _ (hmap hp)).ne'
      (hx.derivWithin_pos (by norm_num) (hproj hp)).ne'
  have hsource3 (k : ℕ) (hk : k ≤ 2) (y : ℝ) (hy : y ∈ t) :
      |partialU D (((partialV D)^[k]) r) (u,y)| ≤ M ∧
      |partialU D (((partialV D)^[k]) φ) (u,y)| ≤ M ∧
      |partialU D (((partialV D)^[k]) (fun p => Real.log (Ω p))) (u,y)| ≤ M := by
    have hh := hsource k hk y hy
    have h1 := abs_nonneg (partialU D (((partialV D)^[k]) r) (u,y))
    have h2 := abs_nonneg (partialU D (((partialV D)^[k]) φ) (u,y))
    have h3 := abs_nonneg (partialU D (((partialV D)^[k]) (fun p => Real.log (Ω p))) (u,y))
    exact ⟨by linarith,by linarith,by linarith⟩
  have hpair (f F : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f D)
      (hF : ContDiffOn ℝ 3 F P)
      (hid : EqOn F (fun p => f (p.1,x p.2)) P)
      (hb : ∀ k : ℕ, k ≤ 2 → ∀ y ∈ t,
        |partialU D (((partialV D)^[k]) f) (u,y)| ≤ M) :=
    htransfer P D J s t u x f (fun p => Real.log (Ω p)) F
      (fun p => Real.log (paperChartLapse J x Ω p))
      hpaper.2.1 hsol.2.1 hx.uniqueDiffOn hs ht hclp hcl hF hlogp hf hlog
      hproj hmap (hx.contDiffOn.of_le (by norm_num)) hSJ hm hlo
      (fun k hk1 hk2 y hy => hxB k hk1 (by omega) y hy) hline hlines hid hidlog
      (fun k hk y hy => ⟨hb k hk y hy,(hsource3 k hk y hy).2.2⟩) j hj z hz
  have hr := hpair r (paperChartField x r) (hsol.2.2.2.1.of_le (by norm_num))
    (hpaper.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl)
    (fun k hk y hy => (hsource3 k hk y hy).1)
  have hφ := hpair φ (paperChartField x φ) hsol.2.2.2.2.1 hpaper.2.2.2.2.1
    (fun _ _ => rfl) (fun k hk y hy => (hsource3 k hk y hy).2.1)
  linarith [hr.1,hr.2,hφ.1]

end CriticalCollapse.BnChainB
