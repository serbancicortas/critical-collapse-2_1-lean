module

public import CriticalCollapse.Proofs.B0ChainA.NegativeChart
public import CriticalCollapse.Proofs.B0ChainA.RadiusLimits
public import CriticalCollapse.Proofs.B0ChainA.TraceRows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 B0x287 Elem

/-- Graph node B0-HYP51 (BRANCH-ZERO L.139,L.289): the exact V-chart
Jacobian transfers the paper radius derivative, including on the initial edge.
The proof uses the source within-domain chain rule and the inverse Jacobian. -/
theorem hyp51_radius_chart {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ}
    {rII rV : ℝ × ℝ → ℝ}
    (hR : UniqueDiffOn ℝ (B0.regionII n Λ uIn))
    (hrV : ContDiffOn ℝ 1 rV (toUV n '' B0.regionII n Λ uIn))
    (he : ∀ p ∈ B0.regionII n Λ uIn, rV (toUV n p) = rII p) :
    ∀ p ∈ B0.regionII n Λ uIn,
      partialV (toUV n '' B0.regionII n Λ uIn) rV (toUV n p) =
        (2*(n : ℝ)*|b0Vchart n p.2|^(2*(n : ℝ)-1)) *
          partialV (B0.regionII n Λ uIn) rII p := by
  intro p hp
  have hd := (CovRootA.centreChartJacobian hn hp.2.2.2).2.1
  have hc := DoubleNull.partial_comp_reparam (hR p hp)
    (I := Set.univ) (J := Iio (0 : ℝ)) (a := fun u : ℝ => u)
    (b := b0VGamma n) (a' := 1) (b' := deriv (b0VGamma n) p.2)
    (fun _ _ => Set.mem_univ _)
    (fun _ h => h.2.2.2)
    (fun q hq => mem_image_of_mem (toUV n) hq)
    (hasDerivWithinAt_id p.1 Set.univ) hd.hasDerivWithinAt
    (hrV.differentiableOn one_ne_zero (toUV n p) (mem_image_of_mem _ hp))
  have he' : EqOn (fun q => rV (toUV n q)) rII (B0.regionII n Λ uIn) := he
  have hx := DoubleNull.partialV_congr he' hp
  have hcV := hc.2
  change partialV (B0.regionII n Λ uIn) (fun q => rV (toUV n q)) p = _ at hcV
  rw [hx] at hcV
  have hJ := (CovRootA.centreChartJacobian hn hp.2.2.2).2.2
  change (2*(n : ℝ)*|b0Vchart n p.2|^(2*(n : ℝ)-1)) *
    deriv (b0VGamma n) p.2 = 1 at hJ
  change partialV (B0.regionII n Λ uIn) rII p =
    deriv (b0VGamma n) p.2 * partialV (toUV n '' B0.regionII n Λ uIn) rV (toUV n p) at hcV
  have hm := congrArg (fun t : ℝ => (2*(n : ℝ)*|b0Vchart n p.2|^(2*(n : ℝ)-1))*t) hcV
  simpa only [← mul_assoc,hJ,one_mul] using hm.symm

/-- Graph node B0-HYP51 (BRANCH-ZERO L.139,L.289): the full physical A4
estimate gives the exact cone asymptotic on any same-field regular extension.
The source coefficient is unchanged through chart transfer and the limit. -/
theorem hyp51_radius_trace {n : ℕ} (hn : 4 ≤ n) {Λ uIn C : ℝ}
    (hΛ : Λ < 0) {ΩII rII φII ΩV rV φV Ω r φ : ℝ × ℝ → ℝ}
    (hsII : IsDoubleNullSolution 3 Λ (B0.regionII n Λ uIn) ΩII rII φII)
    (hsV : IsDoubleNullSolution 3 Λ (toUV n '' B0.regionII n Λ uIn) ΩV rV φV)
    (hs : IsDoubleNullSolution 3 Λ
      (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ω r φ)
    (eR : EqOn r rV (toUV n '' B0.regionII n Λ uIn))
    (hchart : ∀ p ∈ B0.regionII n Λ uIn, rV (toUV n p) = rII p)
    (hA4 : ∀ p ∈ B0.regionII n Λ uIn,
      |partialV (B0.regionII n Λ uIn) rII p - dvRA (b0c n) Λ p| ≤
        C*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) :
    ∀ u ∈ Ico uIn 0,
      |partialV (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) r (u,0) -
        kappaLN n (b0c n) Λ/2*|u|^(b0c n^2+2)| ≤
        C*(|kappaLN n (b0c n) Λ/2*|u|^(b0c n^2+2)| * |u|^(2-b0alpha n)) := by
  let RV := toUV n '' B0.regionII n Λ uIn
  let D := RV ∪ coneC0minus uIn
  have hrvC : ContinuousOn (partialV D r) D :=
    (Calc.contDiffOn_partialV hs.2.1
      (hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 r D)).continuousOn
  have ev : EqOn (partialV D r) (partialV RV rV) RV := by
    intro p hp
    exact (hyp51_word_restrict hsV.2.1 hs.2.1 subset_union_left
      hsV.2.2.2.1 hs.2.2.2.1 eR.symm (j := 1) (by norm_num) ![false] hp).symm
  have hchartV := hyp51_radius_chart hn hsII.2.1
    (hsV.2.2.2.1.of_le (by norm_num)) hchart
  intro u hu
  have hp (V : ℝ) (hV : V ∈ Ioo (b0VC n Λ u) 0) :
      (u,b0vOfV n V) ∈ B0.regionII n Λ uIn := by
    refine ⟨hu.1,hu.2,?_,b0vOfV_neg hV.2⟩
    apply (b0Vchart_le_iff (by omega : 1 ≤ n)
      (b0vC_neg n hΛ hu.2) (b0vOfV_neg hV.2)).mp
    rw [b0Vchart_b0vOfV (by omega : 1 ≤ n) hV.2]
    exact hV.1.le
  have he (V : ℝ) (hV : V < 0) : toUV n (u,b0vOfV n V) = (u,V) := by
    simp only [toUV,b0Vchart_b0vOfV (by omega : 1 ≤ n) hV]
  have hinv (V : ℝ) : b0vOfV n V = -|V|^(2*n) := by
    unfold b0vOfV
    rw [show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; rfl,Real.rpow_natCast]
  apply hyp51_radius_asymptotic hn hΛ hu hrvC
    (gPaper := fun V => partialV (B0.regionII n Λ uIn) rII (u,-|V|^(2*n)))
  · intro V hV
    have h := hchartV (u,b0vOfV n V) (hp V hV)
    rw [he V hV.2,b0Vchart_b0vOfV (by omega : 1 ≤ n) hV.2,hinv V] at h
    have hpV : (u,V) ∈ RV :=
      (reg41_region_iff (by omega : 1 ≤ n) hΛ).2 ⟨hu.1,hu.2,hV.1.le,hV.2⟩
    exact (ev hpV).trans h
  · intro V hV
    simpa only [hinv V] using hA4 (u,b0vOfV n V) (hp V hV)

end CriticalCollapse.B0ChainA
