module

public import CriticalCollapse.Proofs.RiiEps.StripCharts

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-M (L.2699–2718): the first three
one-sided outgoing slice derivatives agree with the iterated frozen partialV
operators, including corners and the w=0 edge. -/
theorem strip_outgoing_jets {uIn uEnd wEnd u : ℝ} {F : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0) (huI : u ∈ Icc uIn uEnd)
    (hF : ContDiffOn ℝ 3 F (strip uIn uEnd wEnd)) :
    let D := strip uIn uEnd wEnd
    (∀ w ∈ Icc wEnd 0,
      iteratedDerivWithin 1 (fun t => F (u,t)) (Icc wEnd 0) w = partialV D F (u,w)) ∧
    (∀ w ∈ Icc wEnd 0,
      iteratedDerivWithin 2 (fun t => F (u,t)) (Icc wEnd 0) w = partialV D (partialV D F) (u,w)) ∧
    (∀ w ∈ Icc wEnd 0,
      iteratedDerivWithin 3 (fun t => F (u,t)) (Icc wEnd 0) w =
        partialV D (partialV D (partialV D F)) (u,w)) := by
  let D := strip uIn uEnd wEnd
  let I := Icc wEnd 0
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hw)
  have h1 : ContDiffOn ℝ 2 (partialV D F) D := Calc.contDiffOn_partialV hD hF
  have h2 : ContDiffOn ℝ 1 (partialV D (partialV D F)) D := Calc.contDiffOn_partialV hD h1
  have hs (G : ℝ × ℝ → ℝ) (hG : DifferentiableOn ℝ G D) :
      EqOn (derivWithin (fun t => G (u,t)) I) (fun w => partialV D G (u,w)) I := by
    intro w hwI
    have hd := (fixed_slice_hasDeriv (hG (u,w) ⟨huI,hwI⟩)).mono
      (show I ⊆ BondiConv2.fixedUSlice D u from fun _ ht => ⟨huI,ht⟩)
    exact hd.derivWithin (uniqueDiffOn_Icc hw w hwI)
  have he1 := hs F (hF.differentiableOn (by norm_num))
  have he2 := hs (partialV D F) (h1.differentiableOn (by norm_num))
  have he3 := hs (partialV D (partialV D F)) (h2.differentiableOn (by norm_num))
  have hi2 : EqOn (iteratedDerivWithin 2 (fun t => F (u,t)) I)
      (fun w => partialV D (partialV D F) (u,w)) I := by
    intro w hwI
    rw [show 2 = 1+1 from rfl,iteratedDerivWithin_succ',iteratedDerivWithin_one]
    exact (derivWithin_congr he1 (he1 hwI)).trans (he2 hwI)
  refine ⟨?_,hi2,?_⟩
  · intro w hwI
    simpa only [iteratedDerivWithin_one] using he1 hwI
  · intro w hwI
    rw [show 3 = 2+1 from rfl,iteratedDerivWithin_succ]
    exact (derivWithin_congr hi2 (hi2 hwI)).trans (he3 hwI)

end CriticalCollapse.RiiEps
