module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set

/-- Graph node BN-02(ii), propagation of the actual cone identity
(TeX L.2311–2328): comparison of the
two prescribed Raychaudhuri ODEs propagates the log-gamma formula on
a closed cone segment. Only one-dimensional characteristic data are
used; existence of a perturbed spacetime solution is not required. -/
theorem bn02_log_gamma_of_cone_ray {a b ε : ℝ} (hab : a < b)
    {Ω Ωε r φ : ℝ → ℝ}
    (hΩ : ContDiffOn ℝ 1 Ω (Icc a b)) (hΩε : ContDiffOn ℝ 1 Ωε (Icc a b))
    (hr : ContDiffOn ℝ 2 r (Icc a b))
    (hΩpos : ∀ x ∈ Icc a b, 0 < Ω x) (hΩεpos : ∀ x ∈ Icc a b, 0 < Ωε x)
    (hslope : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x)
    (hRay : ∀ x ∈ Icc a b,
      derivWithin (fun t => Real.log (Ω t)) (Icc a b) x * derivWithin r (Icc a b) x =
        iteratedDerivWithin 2 r (Icc a b) x + r x*(derivWithin φ (Icc a b) x)^2)
    (hRayε : ∀ x ∈ Icc a b,
      derivWithin (fun t => Real.log (Ωε t)) (Icc a b) x * derivWithin r (Icc a b) x =
        iteratedDerivWithin 2 r (Icc a b) x + r x*((1-ε)*derivWithin φ (Icc a b) x)^2)
    (hinit : Real.log (Ωε a/derivWithin r (Icc a b) a) =
      (1-ε)^2*Real.log (Ω a/derivWithin r (Icc a b) a)+ε*(2-ε)*Real.log 2) :
    ∀ x ∈ Icc a b,
      Real.log (Ωε x/derivWithin r (Icc a b) x) =
        (1-ε)^2*Real.log (Ω x/derivWithin r (Icc a b) x)+ε*(2-ε)*Real.log 2 := by
  let I := Icc a b
  let R := derivWithin r I
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hR : ContDiffOn ℝ 1 R I := hr.derivWithin hI (by norm_num)
  have hW : ContDiffOn ℝ 1 (fun t => Real.log (Ω t)) I :=
    hΩ.log (fun x hx => (hΩpos x hx).ne')
  have hWε : ContDiffOn ℝ 1 (fun t => Real.log (Ωε t)) I :=
    hΩε.log (fun x hx => (hΩεpos x hx).ne')
  have hg (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt
      (fun t => Real.log (Ω t/R t)) (r x*(derivWithin φ I x)^2/R x) I x := by
    have hw := (hW.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hrr := ((hR.differentiableOn one_ne_zero x hx).hasDerivWithinAt).log
      (hslope x hx).ne'
    have he : derivWithin (fun t => Real.log (Ω t)) I x - derivWithin R I x/R x =
        r x*(derivWithin φ I x)^2/R x := by
      have hh := hRay x hx
      rw [show (2:ℕ)=1+1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one] at hh
      change derivWithin (fun t => Real.log (Ω t)) I x * R x =
        derivWithin R I x + r x*(derivWithin φ I x)^2 at hh
      field_simp [show R x ≠ 0 from (hslope x hx).ne']
      nlinarith [hh]
    have heq : EqOn (fun t => Real.log (Ω t/R t))
        (fun t => Real.log (Ω t)-Real.log (R t)) I := by
      intro t ht
      exact Real.log_div (hΩpos t ht).ne' (hslope t ht).ne'
    exact ((hw.sub hrr).congr_of_mem (fun t ht => heq ht) hx).congr_deriv he
  have hgε (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt
      (fun t => Real.log (Ωε t/R t)) ((1-ε)^2*(r x*(derivWithin φ I x)^2/R x)) I x := by
    have hw := (hWε.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hrr := ((hR.differentiableOn one_ne_zero x hx).hasDerivWithinAt).log
      (hslope x hx).ne'
    have he : derivWithin (fun t => Real.log (Ωε t)) I x - derivWithin R I x/R x =
        (1-ε)^2*(r x*(derivWithin φ I x)^2/R x) := by
      have hh := hRayε x hx
      rw [show (2:ℕ)=1+1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one] at hh
      change derivWithin (fun t => Real.log (Ωε t)) I x * R x =
        derivWithin R I x + r x*((1-ε)*derivWithin φ I x)^2 at hh
      field_simp [show R x ≠ 0 from (hslope x hx).ne']
      nlinarith [hh]
    have heq : EqOn (fun t => Real.log (Ωε t/R t))
        (fun t => Real.log (Ωε t)-Real.log (R t)) I := by
      intro t ht
      exact Real.log_div (hΩεpos t ht).ne' (hslope t ht).ne'
    exact ((hw.sub hrr).congr_of_mem (fun t ht => heq ht) hx).congr_deriv he
  have hgRight (x : ℝ) (hx : x ∈ I) :=
    ((hg x hx).const_mul ((1-ε)^2)).add_const (ε*(2-ε)*Real.log 2)
  exact eq_of_has_deriv_right_eq
    (fun x hx => (hgε x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    (fun x hx => (hgRight x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx))
    (fun x hx => (hgε x hx).continuousWithinAt)
    (fun x hx => (hgRight x hx).continuousWithinAt) hinit

end CriticalCollapse.BnChainA
