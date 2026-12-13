module

public import CriticalCollapse.Proofs.GtCore148.GoursatWave

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Goursat GGGou2 DoubleNull

/--: the tangential Raychaudhuri
constraint on either characteristic data interval, with omega=log Omega².
All derivatives are taken within that closed interval. -/
noncomputable def edgeRay (I : Set ℝ) (X : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  iteratedDerivWithin 2 (fun s => (X s).1) I t -
    derivWithin (fun s => (X s).2.1) I t * derivWithin (fun s => (X s).1) I t +
    (X t).1 * (derivWithin (fun s => (X s).2.2) I t)^2

/-- Graph node GT-10: tangential constraints
depend only on the data on the interval, including its endpoints. -/
theorem gt10_edgeRay_congr {I : Set ℝ} {X Y : ℝ → ℝ × ℝ × ℝ}
    (h : EqOn X Y I) {t : ℝ} (ht : t ∈ I) : edgeRay I X t = edgeRay I Y t := by
  have hd : ∀ L : (ℝ × ℝ × ℝ) → ℝ,
      EqOn (derivWithin (fun s => L (X s)) I) (derivWithin (fun s => L (Y s)) I) I := by
    intro L s hs
    exact derivWithin_congr (fun x hx => congrArg L (h hx)) (congrArg L (h hs))
  unfold edgeRay
  simp only [show iteratedDerivWithin 2 (fun s => (X s).1) I t =
      iteratedDerivWithin 2 (fun s => (Y s).1) I t from by
        simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
          derivWithin_congr (hd Prod.fst) (hd Prod.fst ht),
    hd (fun x => x.2.1) ht,hd Prod.fst ht,hd (fun x => x.2.2) ht,h ht]

/-- Graph node GT-10: first and second incoming
partials equal the within-interval derivatives of a characteristic trace. -/
theorem gt10_traceU {u₀ u₁ v₀ v₁ : ℝ} {f : ℝ × ℝ → ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hf : ContDiffOn ℝ 2 f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    {p : ℝ × ℝ} (hp : p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :
    derivWithin (fun s => f (s,p.2)) (uIcc u₀ u₁) p.1 =
      partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f p ∧
    iteratedDerivWithin 2 (fun s => f (s,p.2)) (uIcc u₀ u₁) p.1 =
      partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
        (partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f) p := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex
    ((convex_uIcc _ _).prod (convex_uIcc _ _)) (rectangle_interior_nonempty hu hv)
  have he : EqOn (derivWithin (fun s => f (s,p.2)) (uIcc u₀ u₁))
      (fun s => partialU Q f (s,p.2)) (uIcc u₀ u₁) := by
    intro s hs
    exact (Calc.hasDerivWithinAt_slice_partialU (p := (s,p.2)) hp.2
      (hf.differentiableOn (by norm_num) (s,p.2) ⟨hs,hp.2⟩)).derivWithin
        (uniqueDiffOn_uIcc_of_ne hu s hs)
  have hd := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((contDiffOn_partialU (n := 1) hf hQ).differentiableOn one_ne_zero p hp)
  have hh := (hd.congr_of_mem he hp.1).derivWithin (uniqueDiffOn_uIcc_of_ne hu p.1 hp.1)
  exact ⟨he hp.1,by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hh⟩

/-- Graph node GT-10: first and second outgoing
partials equal the within-interval derivatives of a characteristic trace. -/
theorem gt10_traceV {u₀ u₁ v₀ v₁ : ℝ} {f : ℝ × ℝ → ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hf : ContDiffOn ℝ 2 f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    {p : ℝ × ℝ} (hp : p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :
    derivWithin (fun s => f (p.1,s)) (uIcc v₀ v₁) p.2 =
      partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f p ∧
    iteratedDerivWithin 2 (fun s => f (p.1,s)) (uIcc v₀ v₁) p.2 =
      partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
        (partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f) p := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex
    ((convex_uIcc _ _).prod (convex_uIcc _ _)) (rectangle_interior_nonempty hu hv)
  have he : EqOn (derivWithin (fun s => f (p.1,s)) (uIcc v₀ v₁))
      (fun s => partialV Q f (p.1,s)) (uIcc v₀ v₁) := by
    intro s hs
    exact (Calc.hasDerivWithinAt_slice_partialV (p := (p.1,s)) hp.1
      (hf.differentiableOn (by norm_num) (p.1,s) ⟨hp.1,hs⟩)).derivWithin
        (uniqueDiffOn_uIcc_of_ne hv s hs)
  have hd := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((contDiffOn_partialV (n := 1) hf hQ).differentiableOn one_ne_zero p hp)
  have hh := (hd.congr_of_mem he hp.2).derivWithin (uniqueDiffOn_uIcc_of_ne hv p.2 hp.2)
  exact ⟨he hp.2,by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hh⟩

/-- Graph node GT-10: the incoming constraint
of a classical solution is exactly the tangential data constraint. -/
theorem gt10_constraintU_trace {u₀ u₁ v₀ v₁ : ℝ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hc : ContDiffOn ℝ 2 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    {u : ℝ} (hu' : u ∈ uIcc u₀ u₁) :
    GT03.constraintU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) (u,v₀) =
      edgeRay (uIcc u₀ u₁) (fun s => X (s,v₀)) u := by
  have hp : (u,v₀) ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ := ⟨hu',left_mem_uIcc⟩
  obtain ⟨r1,r2⟩ := gt10_traceU hu hv hc.fst hp
  obtain ⟨w1,-⟩ := gt10_traceU hu hv hc.snd.fst hp
  obtain ⟨f1,-⟩ := gt10_traceU hu hv hc.snd.snd hp
  simp only [GT03.constraintU,Real.log_exp,edgeRay,r1,r2,w1,f1]

/-- Graph node GT-10: the outgoing constraint
of a classical solution is exactly the tangential data constraint. -/
theorem gt10_constraintV_trace {u₀ u₁ v₀ v₁ : ℝ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hc : ContDiffOn ℝ 2 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    {v : ℝ} (hv' : v ∈ uIcc v₀ v₁) :
    GT03.constraintV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) (u₀,v) =
      edgeRay (uIcc v₀ v₁) (fun s => X (u₀,s)) v := by
  have hp : (u₀,v) ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ := ⟨left_mem_uIcc,hv'⟩
  obtain ⟨r1,r2⟩ := gt10_traceV hu hv hc.fst hp
  obtain ⟨w1,-⟩ := gt10_traceV hu hv hc.snd.fst hp
  obtain ⟨f1,-⟩ := gt10_traceV hu hv hc.snd.snd hp
  simp only [GT03.constraintV,Real.log_exp,edgeRay,r1,r2,w1,f1]

end CriticalCollapse.GtCore148
