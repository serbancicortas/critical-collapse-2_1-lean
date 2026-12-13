module

public import CriticalCollapse.Proofs.BnChainD.Trace
public import CriticalCollapse.Proofs.BnChainD.PolygonExhaustion
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181

/-- Graph node BNC-05#trace: derive
the moving-edge estimate and the FULL closed top trace from the actual
ambient fields and their C1 bounds. Eventual segment containment,
one-sided segment derivatives and continuous traces of the extension
are proved internally, including both edge endpoints. The data-limit
input is the analytic consequence of BNC-02, not a named fragment of
that predecessor. The prior read-only scalar trace proof is reused. -/
theorem bnc05_trace_of_ambient_fields {a u X C : ℝ} (hu : a < u) (hX : u < X)
    {un Xn : ℕ → ℝ} (hlu : Tendsto un atTop (𝓝 u)) (hlX : Tendsto Xn atTop (𝓝 X))
    {fn : ℕ → Fin 3 → ℝ × ℝ → ℝ} {g : Fin 3 → ℝ × ℝ → ℝ}
    {dn : ℕ → ℝ → Fin 3 → ℝ} {d : ℝ → Fin 3 → ℝ}
    (hfn : ∀ n j, ContDiffOn ℝ 1 (fn n j) (bnc04Domain a (un n) (Xn n)))
    (hg : ∀ j, ContinuousOn (g j) (bnc04Domain a u X))
    (hbound : ∀ n j, ∀ p ∈ bnc04Domain a (un n) (Xn n),
      |partialU (bnc04Domain a (un n) (Xn n)) (fn n j) p| ≤ C)
    (htrace : ∀ n j, ∀ ξ ∈ Icc (un n) (Xn n), fn n j (un n,ξ) = dn n ξ j)
    (hconv : ∀ j, ∀ p ∈ bnc05OpenPolygon a u X,
      Tendsto (fun n => fn n j p) atTop (𝓝 (g j p)))
    (hdata : ∀ j, ∀ ξ ∈ Ioo u X, Tendsto (fun n => dn n ξ j) atTop (𝓝 (d ξ j)))
    (hd : ∀ j, ContinuousOn (fun ξ => d ξ j) (Icc u X)) :
    (∀ j, ∀ ξ ∈ Ioo u X, ∀ t ∈ Ico a u, ∀ᶠ n in atTop,
      |fn n j (t,ξ)-dn n ξ j| ≤ C*|un n-t|) ∧
      ∀ j, ∀ ξ ∈ Icc u X, g j (u,ξ) = d ξ j := by
  have hQu (j : Fin 3) (ξ : ℝ) (hξ : ξ ∈ Ioo u X) :
      ContinuousOn (fun t => g j (t,ξ)) (Icc a u) :=
    (hg j).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht.1,ht.2,ht.2.trans hξ.1.le,hξ.2.le⟩)
  have hQedge (j : Fin 3) : ContinuousOn (fun ξ => g j (u,ξ)) (Icc u X) :=
    (hg j).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun ξ hξ => ⟨hu.le,le_rfl,hξ.1,hξ.2⟩)
  have hsegments (j : Fin 3) (ξ : ℝ) (hξ : ξ ∈ Ioo u X) (t : ℝ) (ht : t ∈ Ico a u) :
      ∀ᶠ n in atTop,
      ContinuousOn (fun s => fn n j (s,ξ)) (Icc t (un n)) ∧
      (∀ s ∈ Icc t (un n), HasDerivWithinAt (fun s => fn n j (s,ξ))
        (partialU (bnc04Domain a (un n) (Xn n)) (fn n j) (s,ξ)) (Icc t (un n)) s) ∧
      (∀ s ∈ Icc t (un n),
        |partialU (bnc04Domain a (un n) (Xn n)) (fn n j) (s,ξ)| ≤ C) ∧
      fn n j (un n,ξ) = dn n ξ j := by
    filter_upwards [hlu.eventually (eventually_gt_nhds ht.2),
      hlu.eventually (eventually_lt_nhds hξ.1),
      hlX.eventually (eventually_gt_nhds hξ.2)] with n hnt hnu hnX
    have hm : MapsTo (fun s : ℝ => (s,ξ)) (Icc t (un n)) (bnc04Domain a (un n) (Xn n)) :=
      fun s hs => ⟨ht.1.trans hs.1,hs.2,hs.2.trans hnu.le,hnX.le⟩
    refine ⟨(hfn n j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hm,
      ?_,fun s hs => hbound n j (s,ξ) (hm hs),htrace n j ξ ⟨hnu.le,hnX.le⟩⟩
    intro s hs
    have hl : HasDerivWithinAt (fun s : ℝ => (s,ξ)) ((1:ℝ),0) (Icc t (un n)) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ ξ)
    exact ((hfn n j).differentiableOn one_ne_zero _ (hm hs)).hasFDerivWithinAt.comp_hasDerivWithinAt
      s hl hm
  have hscalar (j : Fin 3) := Bnc293.bnc05Trace_of_inputs hu hX ⟨hlu,hdata j⟩
    (fun ξ hξ => hQu j ξ hξ) (hQedge j) (hd j)
    (fun ξ hξ t ht => hconv j (t,ξ) ⟨ht.1,ht.2,ht.2.le.trans hξ.1.le,hξ.2⟩)
    (fun ξ hξ t ht => hsegments j ξ hξ t ht)
  exact ⟨fun j => (hscalar j).1,fun j => (hscalar j).2⟩

end CriticalCollapse.BnChainD
