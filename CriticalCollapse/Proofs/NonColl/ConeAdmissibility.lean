module

public import CriticalCollapse.Proofs.EpsChainA.Lapse
public import CriticalCollapse.Proofs.GtCore148.GoursatEdges

@[expose] public section

namespace CriticalCollapse.NonColl

open Set
open scoped ContDiff

/-- Graph nodes P:non-collapsing-data-definition and
P:non-collapsing-data-definition#local-existence-near-corner
(Definition 6.1, L.2308–2317): the actual interior prescription gives
admissible common-chart cone data on every compact vertex interval.
The positive normalized lapse is constructed by the landed source ODE;
its complete uniqueness clause is retained. Ray v, vertex conditions,
regularity and positivity are conclusions. Corner compatibility and
BN-07 existence are separate obligations. -/
theorem nonCollapsingDataDefinition_interiorConeAdmissibility
    {a b ε : ℝ} (hab : a < b) (hb : b < 0) {r φ : ℝ → ℝ}
    (hr : ContDiffOn ℝ ∞ r (Ico a 0)) (hφ : ContDiffOn ℝ ∞ φ (Ico a 0))
    (hrv : ∀ v ∈ Ico a 0, 0 < derivWithin r (Ico a 0) v)
    (hra : r a = 0) (hrva : derivWithin r (Ico a 0) a = 1/2) :
    ∃ Ω : ℝ → ℝ,
      ContDiffOn ℝ ∞ Ω (Ico a 0) ∧ (∀ v ∈ Ico a 0, 0 < Ω v) ∧ Ω a = 1 ∧
      (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log ((Ω t)^2))
        ((derivWithin (derivWithin r (Ico a 0)) (Ico a 0) v +
          r v * ((1-ε)*derivWithin φ (Ico a 0) v)^2) /
            derivWithin r (Ico a 0) v) (Ico a 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a = 1 →
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log ((other t)^2))
          ((derivWithin (derivWithin r (Ico a 0)) (Ico a 0) v +
            r v * ((1-ε)*derivWithin φ (Ico a 0) v)^2) /
              derivWithin r (Ico a 0) v) (Ico a 0) v) → EqOn other Ω (Ico a 0)) ∧
      let XL := fun v => (r v,Real.log ((Ω v)^2),(1-ε)*φ v)
      ContDiffOn ℝ 3 XL (Icc a b) ∧
      ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc a b) ∧
      (∀ v ∈ Icc a b, GtCore148.edgeRay (Icc a b) XL v = 0) ∧
      ((XL a).1 = 0 ∧ derivWithin (fun v => (XL v).1) (Icc a b) a = 1/2 ∧
        (XL a).2.1 = 0) ∧
      (∀ v ∈ Icc a b, 0 < derivWithin (fun w => (XL w).1) (Icc a b) v) ∧
      (∀ v ∈ Ioc a b, 0 < (XL v).1) := by
  have ha : a < 0 := hab.trans hb
  obtain ⟨Ω,hΩ,hpos,hΩa,hODE,huniq⟩ :=
    EpsChainA.nonCollapsingDataOnUEpsilonDefinition_lapseOdeInterior ha ε hr hφ hrv
  refine ⟨Ω,hΩ,hpos,hΩa,hODE,huniq,?_⟩
  let S := Icc a b
  let T := Ico a 0
  have hST : S ⊆ T := fun _ hv => ⟨hv.1,hv.2.trans_lt hb⟩
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hab
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_Ico a 0
  have hdr : EqOn (derivWithin r S) (derivWithin r T) S := by
    intro v hv
    exact derivWithin_subset hST (hS v hv) (hr.differentiableOn (by simp) v (hST hv))
  have hdφ : EqOn (derivWithin φ S) (derivWithin φ T) S := by
    intro v hv
    exact derivWithin_subset hST (hS v hv) (hφ.differentiableOn (by simp) v (hST hv))
  have hrD : ContDiffOn ℝ ∞ (derivWithin r T) T :=
    (contDiffOn_infty_iff_derivWithin hT).mp hr |>.2
  have hddr : ∀ v ∈ S, derivWithin (derivWithin r S) S v =
      derivWithin (derivWithin r T) T v := by
    intro v hv
    rw [derivWithin_congr hdr (hdr hv)]
    exact derivWithin_subset hST (hS v hv) (hrD.differentiableOn (by simp) v (hST hv))
  have hlog : ContDiffOn ℝ ∞ (fun v => Real.log ((Ω v)^2)) T :=
    (hΩ.pow 2).log (fun v hv => (sq_pos_of_pos (hpos v hv)).ne')
  have hscale : ∀ v ∈ S,
      derivWithin (fun t => (1-ε)*φ t) S v = (1-ε)*derivWithin φ T v := by
    intro v hv
    rw [derivWithin_const_mul_field,hdφ hv]
  have hmono : StrictMonoOn r S :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) (hr.continuousOn.mono hST)
      (fun x hx => ((hr.differentiableOn (by simp) x (hST (interior_subset hx))).hasDerivWithinAt).mono
        (interior_subset.trans hST))
      (fun x hx => hrv x (hST (interior_subset hx)))
  refine ⟨((hr.of_le (by simp)).mono hST).prodMk
      (((hlog.of_le (by simp)).mono hST).prodMk
        (contDiffOn_const.mul ((hφ.of_le (by simp)).mono hST))),
    (hr.of_le (by simp)).mono hST,?_,?_,?_,?_⟩
  · intro v hv
    have hd := ((hODE v (hST hv)).mono hST).derivWithin (hS v hv)
    have hn := (hrv v (hST hv)).ne'
    have hh := (eq_div_iff hn).mp hd
    dsimp only [GtCore148.edgeRay]
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_one,hddr v hv,
      hdr hv,hscale v hv]
    linarith
  · exact ⟨hra,(hdr (left_mem_Icc.mpr hab.le)).trans hrva,by simp [hΩa]⟩
  · intro v hv
    exact (hdr hv).symm ▸ hrv v (hST hv)
  · intro v hv
    have hlt := hmono (left_mem_Icc.mpr hab.le) ⟨hv.1.le,hv.2⟩ hv.1
    rwa [hra] at hlt

end CriticalCollapse.NonColl
