module

public import CriticalCollapse.Proofs.Gt06b.GT06
public import CriticalCollapse.Proofs.GtCore148.GoursatEdges
public import CriticalCollapse.Proofs.YClass.Y1

@[expose] public section
namespace CriticalCollapse.Ap263
open Set MeasureTheory GtCore148

/-- and GT-06: the logarithm of the forced cone
lapse, as a function of area radius, with derivatives within [0,rIn]. -/
noncomputable def conePrimitive (rIn : ℝ) (φd : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in 0..x, s * (derivWithin φd (Icc 0 rIn) s)^2

/--: the complete outgoing triple
(r,log Omega²,phi) on the prescribed initial cone. -/
noncomputable def forwardConeDatum (rIn : ℝ) (φd : ℝ → ℝ) (v : ℝ) : ℝ × ℝ × ℝ :=
  (v/2,conePrimitive rIn φd (v/2),φd (v/2))

/-- Graph node GT-LE-OPEN: C2 data give a C2
primitive for the logarithmic lapse and its exact within-interval derivative. -/
theorem conePrimitive_regular {rIn : ℝ} {φd : ℝ → ℝ} (hr : 0 < rIn)
    (hφ : ContDiffOn ℝ 2 φd (Icc 0 rIn)) :
    ContDiffOn ℝ 2 (conePrimitive rIn φd) (Icc 0 rIn) ∧
    (∀ x ∈ Icc 0 rIn, HasDerivWithinAt (conePrimitive rIn φd)
      (x * (derivWithin φd (Icc 0 rIn) x)^2) (Icc 0 rIn) x) := by
  let I := Icc 0 rIn
  let q := fun s => s * (derivWithin φd I s)^2
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hr
  have hd : ContDiffOn ℝ 1 (derivWithin φd I) I :=
    ((contDiffOn_succ_iff_derivWithin (n := 1) hI).1 hφ).2.2
  have hq : ContDiffOn ℝ 1 q I := contDiffOn_id.mul (hd.pow 2)
  have hQ : ∀ x ∈ I, HasDerivWithinAt (conePrimitive rIn φd) (q x) I x := by
    intro x hx
    let : Fact (x ∈ I) := ⟨hx⟩
    have hInt : IntervalIntegrable q volume 0 x :=
      (hq.continuousOn.mono (by
        intro y hy
        rw [uIcc_of_le hx.1] at hy
        exact ⟨hy.1,hy.2.trans hx.2⟩)).intervalIntegrable
    have hm := hq.continuousOn.stronglyMeasurableAtFilter_nhdsWithin
      (μ := volume) measurableSet_Icc x
    exact intervalIntegral.integral_hasDerivWithinAt_right hInt
      (s := I) (t := I) hm (hq.continuousOn x hx)
  refine ⟨?_,hQ⟩
  apply (contDiffOn_succ_iff_derivWithin (n := 1) hI).2
  refine ⟨fun x hx => (hQ x hx).differentiableWithinAt,?_,?_⟩
  · intro hn
    cases hn
  · exact hq.congr (fun x hx => (hQ x hx).derivWithin (hI x hx))

/-- Graph node GT-LE-OPEN: the forced full cone
data have C2 regularity, C3 radius regularity, and satisfy the outgoing Ray
constraint. No pre-existing development on the full cone is assumed. -/
theorem forwardConeDatum_regular {rIn : ℝ} {φd : ℝ → ℝ} (hr : 0 < rIn)
    (hφ : ContDiffOn ℝ 2 φd (Icc 0 rIn)) :
    ContDiffOn ℝ 2 (forwardConeDatum rIn φd) (Icc 0 (2*rIn)) ∧
    ContDiffOn ℝ 3 (fun v => (forwardConeDatum rIn φd v).1) (Icc 0 (2*rIn)) ∧
    (∀ v ∈ Icc 0 (2*rIn), edgeRay (Icc 0 (2*rIn)) (forwardConeDatum rIn φd) v = 0) := by
  obtain ⟨hQ,hQd⟩ := conePrimitive_regular hr hφ
  let I := Icc 0 rIn
  let J := Icc 0 (2*rIn)
  have hmap : MapsTo (fun v : ℝ => v/2) J I := by
    intro v hv
    exact ⟨by dsimp; linarith [hv.1],by dsimp; linarith [hv.2]⟩
  have hh : ContDiffOn ℝ 2 (fun v : ℝ => v/2) J := by fun_prop
  have hQv := hQ.comp hh hmap
  have hφv := hφ.comp hh hmap
  refine ⟨hh.prodMk (hQv.prodMk hφv),by dsimp [forwardConeDatum]; fun_prop,?_⟩
  intro v hv
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hr
  have hdhalf (x : ℝ) : HasDerivWithinAt (fun t : ℝ => t/2) (1/2) J x :=
    (hasDerivWithinAt_id x J).div_const 2
  have er (x : ℝ) (hx : x ∈ J) : derivWithin (fun t : ℝ => t/2) J x = 1/2 :=
    (hdhalf x).derivWithin (hJ x hx)
  have er2 : iteratedDerivWithin 2 (fun t : ℝ => t/2) J v = 0 := by
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    rw [derivWithin_congr er (er v hv)]
    exact congrFun (derivWithin_const J (1/2 : ℝ)) v
  have eω : derivWithin (fun t => conePrimitive rIn φd (t/2)) J v =
      ((v/2) * (derivWithin φd I (v/2))^2) * (1/2) := by
    exact ((hQd _ (hmap hv)).comp v (hdhalf v) hmap).derivWithin (hJ v hv)
  have eφ : derivWithin (fun t => φd (t/2)) J v = derivWithin φd I (v/2) * (1/2) := by
    exact (((hφ.differentiableOn (by norm_num) _ (hmap hv)).hasDerivWithinAt).comp
      v (hdhalf v) hmap).derivWithin (hJ v hv)
  change iteratedDerivWithin 2 (fun t : ℝ => t/2) J v -
    derivWithin (fun t => conePrimitive rIn φd (t/2)) J v * derivWithin (fun t : ℝ => t/2) J v +
    (v/2) * (derivWithin (fun t => φd (t/2)) J v)^2 = 0
  rw [er2,eω,eφ,er v hv]
  ring

/-- Graph node GT-LE-OPEN: on the corner cone,
the complete triple equals the forced data. The primitive uses the full
source datum interval; restriction of its derivative is justified explicitly. -/
theorem forwardConeDatum_agrees {Λ rIn δ : ℝ} {φd : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hδ : 0 < δ) (hδR : δ ≤ 2*rIn)
    (hφd : ContDiffOn ℝ 2 φd (Icc 0 rIn))
    (hd : IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ω r φ) :
    ∀ v ∈ Icc 0 δ,
      (r (0,v),Real.log (Ω (0,v)),φ (0,v)) = forwardConeDatum rIn φd v := by
  intro v hv
  have hvs : v ∈ Icc 0 (2*(δ/2)) := by simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hv
  have hdata := Gt06b.gt06_coneRadiusAndScalar hd (p := (0,v)) ⟨rfl,hvs⟩
  have hΩ := Gt06b.gt06_coneOmegaFormula hd hvs
  have hsub : Icc 0 (δ/2) ⊆ Icc 0 rIn := Icc_subset_Icc le_rfl (by linarith)
  have he : EqOn (derivWithin φd (Icc 0 (δ/2))) (derivWithin φd (Icc 0 rIn)) (Icc 0 (δ/2)) := by
    intro x hx
    exact derivWithin_subset hsub (uniqueDiffOn_Icc (by linarith : 0 < δ/2) x hx)
      (hφd.differentiableOn (by norm_num) x (hsub hx))
  have eint : (∫ s in 0..(v/2), s * (derivWithin φd (Icc 0 (δ/2)) s)^2) = conePrimitive rIn φd (v/2) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc 0 (δ/2) := by
      rw [uIcc_of_le (by linarith [hv.1] : 0 ≤ v/2)] at hs
      exact ⟨hs.1,by linarith [hs.2,hv.2]⟩
    change s * (derivWithin φd (Icc 0 (δ/2)) s)^2 = s * (derivWithin φd (Icc 0 rIn) s)^2
    rw [he hs']
  rw [eint] at hΩ
  change (r (0,v),Real.log (Ω (0,v)),φ (0,v)) = (v/2,conePrimitive rIn φd (v/2),φd (v/2))
  exact Prod.ext hdata.1 (Prod.ext (by change Real.log (Ω (0,v)) = _; rw [hΩ,Real.log_exp]) hdata.2)

end CriticalCollapse.Ap263
