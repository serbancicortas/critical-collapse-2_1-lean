module

public import CriticalCollapse.Proofs.LocexLean.Jets
public import CriticalCollapse.Proofs.LocexLean.JetLapse
public import CriticalCollapse.Proofs.LocexLean.JetTriangleScalar

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Finset Loc4 Loc4b

/-- Graph node LOCEX-JET: the polynomial lapse
wave equation extends from positive radius to the full closed centre triangle,
using exactly the base regularities W C² and φ C¹. -/
theorem locexJet_lapse_polynomial_triangle {a δ Λ : ℝ} (hδ : 0 < δ)
    {W φ : ℝ × ℝ → ℝ} (hW : ContDiffOn ℝ 2 W (deltaJ a δ))
    (hφ : ContDiffOn ℝ 1 φ (deltaJ a δ)) (hpos : ∀ q ∈ deltaJ a δ, 0 < W q)
    (heq : ∀ p ∈ deltaJ a δ, 0 < p.1 →
      partialU (deltaJ a δ) (partialU (deltaJ a δ) (fun q => Real.log (W q))) p -
      partialV (deltaJ a δ) (partialV (deltaJ a δ) (fun q => Real.log (W q))) p =
      partialV (deltaJ a δ) φ p ^ 2 - partialU (deltaJ a δ) φ p ^ 2 + 2 * |Λ| * W p) :
    ∀ p ∈ deltaJ a δ,
      W p * partialU (deltaJ a δ) (partialU (deltaJ a δ) W) p =
      W p * partialV (deltaJ a δ) (partialV (deltaJ a δ) W) p +
      partialU (deltaJ a δ) W p ^ 2 - partialV (deltaJ a δ) W p ^ 2 +
      W p ^ 2*(partialV (deltaJ a δ) φ p ^ 2 - partialU (deltaJ a δ) φ p ^ 2) +
      2 * |Λ| * W p ^ 3 := by
  let D := deltaJ a δ
  have hD := uniqueDiffOn_deltaJ a hδ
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
  apply locexJet_extend_equation hδ (hW.continuousOn.mul hWuu)
  · exact (((hW.continuousOn.mul hWvv).add (hWu.continuousOn.pow 2)).sub
      (hWv.continuousOn.pow 2) |>.add
      ((hW.continuousOn.pow 2).mul ((hφv.pow 2).sub (hφu.pow 2)))).add
      (continuousOn_const.mul (hW.continuousOn.pow 3))
  · intro p hp hρ
    exact locexJet_lapse_polynomial hD hW hpos hp (heq p hp hρ)

/-- Graph node LOCEX-JET: the first nontrivial
lapse jet is W₂=(F′)²+2|Λ| on the whole closed centre interval, at exactly W C², φ C¹. -/
theorem locexJet_lapse_two {a δ Λ : ℝ} (hδ : 0 < δ)
    {W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W (deltaJ a δ)) (hφ : ContDiffOn ℝ 1 φ (deltaJ a δ))
    (hpos : ∀ q ∈ deltaJ a δ, 0 < W q)
    (heq : ∀ p ∈ deltaJ a δ, 0 < p.1 →
      partialU (deltaJ a δ) (partialU (deltaJ a δ) (fun q => Real.log (W q))) p -
      partialV (deltaJ a δ) (partialV (deltaJ a δ) (fun q => Real.log (W q))) p =
      partialV (deltaJ a δ) φ p ^ 2 - partialU (deltaJ a δ) φ p ^ 2 + 2 * |Λ| * W p)
    (hc : ∀ t ∈ Icc a (a+δ), W (0,t) = 1 ∧ partialU (deltaJ a δ) W (0,t) = 0 ∧
      φ (0,t) = F t ∧ partialU (deltaJ a δ) φ (0,t) = 0) :
    ∀ t ∈ Icc a (a+δ), centreJet (deltaJ a δ) W 2 t =
      derivWithin F (Icc a (a+δ)) t ^ 2 + 2 * |Λ| := by
  let D := deltaJ a δ
  let I := Icc a (a+δ)
  have hD := uniqueDiffOn_deltaJ a hδ
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hm : ∀ t ∈ I, ((0 : ℝ),t) ∈ D :=
    fun t ht => ⟨le_rfl,by linarith,by simpa using ht.1,by simpa using ht.2⟩
  intro t ht
  have hW0 := (hc t ht).1
  have hW1 := (hc t ht).2.1
  have hφ0 : EqOn (fun s => φ (0,s)) F I := fun s hs => (hc s hs).2.2.1
  have hφ1 := (hc t ht).2.2.2
  have hWt : partialV D W (0,t) = 0 := locexJet_centre_partialV_zero hI hm
    (hW.differentiableOn (by norm_num)) (fun s hs => (hc s hs).1) ht
  have hWtt : partialV D (partialV D W) (0,t) = 0 := by
    rw [← locexJet_trace_second hD hI hm hW ht]
    exact locexJet_second_of_constant (fun s hs => (hc s hs).1) ht
  have hφt : partialV D φ (0,t) = derivWithin F I t := by
    rw [← locexJet_trace_derivWithin hI hm (hφ.differentiableOn (by norm_num)) ht,
      derivWithin_congr hφ0 (hφ0 ht)]
  have hp := locexJet_lapse_polynomial_triangle hδ hW hφ hpos heq (0,t) (hm t ht)
  change (partialU D)^[2] W (0,t) = _
  dsimp only [D,I] at hWt hWtt hφt
  simpa [hW0,hW1,hWt,hWtt,hφ1,hφt,Function.iterate_succ_apply] using hp

end CriticalCollapse.LocexLean
