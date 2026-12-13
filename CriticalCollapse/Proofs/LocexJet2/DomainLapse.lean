module

public import CriticalCollapse.Proofs.LocexJet2.DomainRadius

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Finset Loc4 Loc4b LocexLean

/-- Graph node LOCEX-JET: the polynomial lapse
wave equation extends from positive radius to the regular local half-domain,
using exactly the base regularities W C² and φ C¹. -/
theorem locexJet_lapse_polynomial_domain {D : Set (ℝ × ℝ)} {I : Set ℝ}
    (hd : JetDomain D I) {Λ : ℝ}
    {W φ : ℝ × ℝ → ℝ} (hW : ContDiffOn ℝ 2 W D)
    (hφ : ContDiffOn ℝ 1 φ D) (hpos : ∀ q ∈ D, 0 < W q)
    (heq : ∀ p ∈ D, 0 < p.1 →
      partialU D (partialU D (fun q => Real.log (W q))) p -
      partialV D (partialV D (fun q => Real.log (W q))) p =
      partialV D φ p ^ 2 - partialU D φ p ^ 2 + 2 * |Λ| * W p) :
    ∀ p ∈ D,
      W p * partialU D (partialU D W) p =
      W p * partialV D (partialV D W) p +
      partialU D W p ^ 2 - partialV D W p ^ 2 +
      W p ^ 2*(partialV D φ p ^ 2 - partialU D φ p ^ 2) +
      2 * |Λ| * W p ^ 3 := by
  have hD := hd.unique_diff
  have hWu : ContDiffOn ℝ 1 (partialU D W) D := contDiffOn_dirD (e := (1,0)) hD hW
  have hWv : ContDiffOn ℝ 1 (partialV D W) D := contDiffOn_dirD (e := (0,1)) hD hW
  have hWuu : ContinuousOn (partialU D (partialU D W)) D :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hD hWu).continuousOn
  have hWvv : ContinuousOn (partialV D (partialV D W)) D :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hD hWv).continuousOn
  have hφu : ContinuousOn (partialU D φ) D :=
    (contDiffOn_dirD (e := (1,0)) (n := 0) hD hφ).continuousOn
  have hφv : ContinuousOn (partialV D φ) D :=
    (contDiffOn_dirD (e := (0,1)) (n := 0) hD hφ).continuousOn
  apply locexJet_extend_domain hd (hW.continuousOn.mul hWuu)
  · exact (((hW.continuousOn.mul hWvv).add (hWu.continuousOn.pow 2)).sub
      (hWv.continuousOn.pow 2) |>.add
      ((hW.continuousOn.pow 2).mul ((hφv.pow 2).sub (hφu.pow 2)))).add
      (continuousOn_const.mul (hW.continuousOn.pow 3))
  · intro p hp hρ
    exact locexJet_lapse_polynomial hD hW hpos hp (heq p hp hρ)


end CriticalCollapse.LocexJet2
