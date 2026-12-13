module

public import CriticalCollapse.Proofs.Eps290.RaychaudhuriChange
public import CriticalCollapse.Proofs.P66ExtB.ConeRay

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.Prio11
open Set

/-- Source L.2311-2328: the product-form Ray equation in Definition 6.1
gives the logarithmic ODE for the actual prescribed lapse. Equality of the
radius and scalar data is differentiated within their original domain. -/
theorem characteristicODE_of_prescribed_ray {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {ε : ℝ} {r φ rold φold Ωε : ℝ → ℝ}
    (hφ : DifferentiableOn ℝ φ S) (hΩ : ContDiffOn ℝ 1 Ωε S)
    (hΩpos : ∀ x ∈ S, 0 < Ωε x) (hrpos : ∀ x ∈ S, derivWithin r S x ≠ 0)
    (hData : ∀ x ∈ S, rold x = r x ∧ φold x = (1-ε)*φ x)
    (hRay : ∀ x ∈ S, derivWithin (fun t => Real.log (Ωε t)) S x*derivWithin rold S x =
      iteratedDerivWithin 2 rold S x+rold x*(derivWithin φold S x)^2) :
    ∀ x ∈ S, HasDerivWithinAt (fun t => Real.log (Ωε t))
      (Eps290.raychaudhuriCoefficient S ε r φ x) S x := by
  intro x hx
  have hdr : derivWithin rold S x = derivWithin r S x := by
    simpa only [iteratedDerivWithin_one] using
      iteratedDerivWithin_congr (fun t ht => (hData t ht).1) hx (n := 1)
  have hddr := iteratedDerivWithin_congr (fun t ht => (hData t ht).1) hx (n := 2)
  have hdp : derivWithin φold S x = (1-ε)*derivWithin φ S x :=
    (((hφ x hx).hasDerivWithinAt.const_mul (1-ε)).congr_of_mem
      (fun t ht => (hData t ht).2) hx).derivWithin (hS x hx)
  have hh := hRay x hx
  rw [hdr,hddr,hdp,(hData x hx).1] at hh
  have hd := ((hΩ.log (fun t ht => (hΩpos t ht).ne')).differentiableOn
    (by norm_num) x hx).hasDerivWithinAt
  convert hd using 1
  unfold Eps290.raychaudhuriCoefficient
  apply (div_eq_iff (hrpos x hx)).2
  simpa only [show (2 : ℕ) = 1+1 from rfl,iteratedDerivWithin_succ,
    iteratedDerivWithin_one,iteratedDerivWithin_zero] using hh.symm

/-- Source L.791-795 and L.2311-2328: restricting an actual background
solution gives its characteristic logarithmic lapse ODE. The background
Ray equation and the trace derivative are derived from the frozen solution. -/
theorem background_characteristicODE {Λ u : ℝ} {I S : Set ℝ}
    (hu : u ∈ I) (hS : UniqueDiffOn ℝ S) {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (I ×ˢ S) Ω r φ)
    (hrpos : ∀ p ∈ I ×ˢ S, 0 < partialV (I ×ˢ S) r p) :
    ∀ x ∈ S, HasDerivWithinAt (fun t => Real.log (Ω (u,t)))
      (Eps290.raychaudhuriCoefficient S 0 (fun t => r (u,t)) (fun t => φ (u,t)) x) S x := by
  have hmap : MapsTo (fun t => (u,t)) S (I ×ˢ S) := fun t ht => ⟨hu,ht⟩
  have htrace {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f (I ×ˢ S)) :
      ContDiffOn ℝ m (fun t => f (u,t)) S :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hd : ∀ x ∈ S, derivWithin (fun t => r (u,t)) S x = partialV (I ×ˢ S) r (u,x) := by
    intro x hx
    simpa only [Function.iterate_one,iteratedDerivWithin_one] using
      (GGGou2.iterate_partialV_edge hS hsol.2.1 hu 1
        (hsol.2.2.2.1.of_le (by norm_num)) x hx).symm
  apply characteristicODE_of_prescribed_ray (ε := 0)
    (rold := fun t => r (u,t)) (φold := fun t => φ (u,t)) hS
    ((htrace hsol.2.2.2.2.1).differentiableOn (by norm_num))
    ((htrace hsol.2.2.1).of_le (by norm_num))
    (fun x hx => hsol.2.2.2.2.2.1 _ (hmap hx))
    (fun x hx => by rw [hd x hx]; exact (hrpos _ (hmap hx)).ne')
    (fun _ _ => ⟨rfl,by simp⟩)
  intro x hx
  have hh := (P66ExtB.coneRayV_of_solution hu hS hsol hrpos x hx).1
  dsimp only at hh ⊢
  linarith

end CriticalCollapse.Prio11
