module

public import CriticalCollapse.Proofs.RrChainD.PrescribedConeCarriers
public import CriticalCollapse.Proofs.NonColl.CentreNormalization
public import CriticalCollapse.Proofs.Gcc258.Data

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 B0x287 DoubleNull Elem GammaCe Gcc258 Geom LocRi191 NCData RrChainD
open scoped ContDiff

/-- The attained mixed family's fixed-epsilon continuation inputs.
The actual cone carriers give the positive radial derivative in the
mixed chart and identify its exterior lapse with the source cone lapse
on the entire original outgoing interval (BNASM-CLOSE §2). -/
theorem bnasm_prescribed_cone_closure {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn t v b V₀ eps : ℝ} (hΛ : Λ < 0)
    (hu : uIn < t) (htv : t < v) (hvb : v < b) (hb : b < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hBG : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hExt : ∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2))
    {K J : ℝ → ℝ}
    (hJ : ∀ x, HasDerivAt K (J x) x ∧ 0 < J x)
    (hK : EqOn K (inverseOutgoingChart n) (Icc (b0Vchart n t) (b0Vchart n b)))
    (hChart : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0Vchart n t) V₀))
      (Icc (b0Vchart n t) V₀) (Icc t (K V₀))) :
    let a := phiCenterLog (cEps (b0c n) eps)
    let X := K V₀
    let L := b0Vchart n t
    let V := b0Vchart n v
    ∀ {XL : ℝ → ℝ × ℝ × ℝ},
    ∀ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1)
      (fun p => (mixedDatum t a XL p).2.2),
    (∀ x ∈ Icc L V₀, d.radius (t,K x) = r (t,x) ∧
      d.scalar (t,K x) = (1-eps)*φ (t,x)) →
    t < K 0 ∧
    (∀ ξ ∈ Icc t X, 0 < derivWithin (fun y => (XL y).1) (Icc t X) ξ) ∧
    ∃ D : NonCollapsingInteriorData t eps Λ,
    ∃ E : NonCollapsingExteriorData D v V V₀,
      E.OmegaSq = Ω ∧ E.radius = r ∧
      ∀ x ∈ Icc V V₀, E.OmegaEpsSq (t,x) = d.lapse (t,K x)*J x := by
  intro a X L V XL d hTrace
  have hn1 : 1 ≤ n := by omega
  have ht := htv.trans (hvb.trans hb)
  have hv := hvb.trans hb
  have hL : L < V := (b0Vchart_lt_iff hn1 ht hv).2 htv
  have hV : V < 0 := b0Vchart_neg hv
  have hKpaper (y : ℝ) (hy : y ∈ Icc t v) : K (b0Vchart n y) = y :=
    (strip2G_wholeCone_seamChart hn1 (htv.trans hvb) hy.1 (hy.2.trans hvb.le) hb
      hK (fun x => (hJ x).1)).1
  have hKV : K V = v := hKpaper v ⟨htv.le,le_rfl⟩
  have hL0 : L < 0 := hL.trans hV
  have hVtop : V < V₀ := hV.trans hV₀
  have hK0 : t < K 0 := htv.trans (hKV ▸ hChart.strictMonoOn
    ⟨hL.le,hVtop.le⟩ ⟨hL0.le,hV₀.le⟩ hV)
  have hCenter := NonColl.nonCollapsingDataDefinition_centerNormalization hu
    (a := a) (fun y hy => by
      have hy0 := hy.2.trans_lt ht
      unfold a phiCenterLog
      exact (Real.differentiableAt_log (neg_ne_zero.mpr hy0.ne)).comp y
        differentiableAt_id.neg |>.const_mul _) d
  obtain ⟨D,E,hDD,_,hDR,_,_,hEO,hER,_,hETrace⟩ :=
    strip2G_prescribedConeCarriers hn hΛ hu htv hvb hb hV₀ hBG hExt hK hJ hChart rfl d hCenter hTrace
  have hXL (y : ℝ) (hy : y ∈ Icc t X) : d.radius (t,y) = (XL y).1 := by
    have h := d.data.2.1 (show (t,y) ∈ dataM uIn t X from Or.inr ⟨rfl,hy.1,hy.2⟩)
    simpa only [mixedDatum,ite_true] using h
  have hRight := hChart.mapsTo (show V ∈ Icc L V₀ from ⟨hL.le,hVtop.le⟩)
  rw [hKV] at hRight
  have hJsub : Icc t v ⊆ Icc t X := Icc_subset_Icc le_rfl hRight.2
  have hDcone : MapsTo (fun s : ℝ => (t,s)) (Icc t v) D.domain :=
    fun y hy => D.cone y ⟨hy.1,hy.2.trans_lt hv⟩
  have hClip (y : ℝ) (hy : y ∈ Icc t v) :
      (XL y).1 = D.radius (t,y) := by
    rw [← hXL y (hJsub hy),hDR]
    have hx : b0Vchart n y ∈ Icc L V₀ :=
      ⟨(b0Vchart_le_iff hn1 ht (hy.2.trans_lt hv)).2 hy.1,(b0Vchart_neg (hy.2.trans_lt hv)).le.trans hV₀.le⟩
    have hh := (hTrace _ hx).1
    rw [hKpaper y hy] at hh
    exact hh
  refine ⟨hK0,?_,D,E,hEO,hER,hETrace⟩
  intro ξ hξ
  let x := Function.invFunOn K (Icc L V₀) ξ
  have hx : x ∈ Icc L V₀ := hChart.mapsTo_inv hξ
  have hKx : K x = ξ := hChart.rightInvOn hξ
  have hConeDom : MapsTo (fun y : ℝ => (t,y)) (Icc t X) d.domain :=
    fun y hy => d.contains (Or.inr ⟨rfl,hy.1,hy.2⟩)
  have hCD := d.solution.2.2.2.1.comp
    (show ContDiffOn ℝ 4 (fun y : ℝ => (t,y)) (Icc t X) by fun_prop) hConeDom
  have hDiff : DifferentiableOn ℝ (fun y => (XL y).1) (Icc t X) :=
    (hCD.congr (fun y hy => (hXL y hy).symm)).differentiableOn (by norm_num)
  by_cases hξv : ξ ≤ v
  · have hξ' : ξ ∈ Icc t v := ⟨hξ.1,hξv⟩
    have hdu := uniqueDiffOn_Icc htv ξ hξ'
    rw [← derivWithin_subset hJsub hdu (hDiff ξ hξ),
      derivWithin_congr hClip (hClip ξ hξ')]
    have hline : HasDerivWithinAt (fun y : ℝ => (t,y)) (0,1) (Icc t v) ξ := by
      simpa using (hasDerivWithinAt_const ξ (Icc t v) t).prodMk (hasDerivWithinAt_id ξ (Icc t v))
    have hd := (D.solution.2.2.2.1.differentiableOn (by norm_num) _ (hDcone hξ')).hasFDerivWithinAt
    have hDer := (hd.comp_hasDerivWithinAt ξ hline hDcone).derivWithin hdu
    change derivWithin (fun y => D.radius (t,y)) (Icc t v) ξ = partialV D.domain D.radius (t,ξ) at hDer
    rw [hDer]
    exact D.dRadius_pos ξ ⟨hξ.1,hξv.trans_lt hv⟩
  · have hxV : x ∈ Icc V V₀ := ⟨by
      by_contra! h
      have hh := hChart.strictMonoOn hx ⟨hL.le,hVtop.le⟩ h
      rw [hKx,hKV] at hh
      exact hξv hh.le, hx.2⟩
    have hMap : MapsTo K (Icc V V₀) (Icc t X) :=
      fun _ hy => hChart.mapsTo ⟨hL.le.trans hy.1,hy.2⟩
    have hEq : EqOn ((fun y => (XL y).1) ∘ K) (fun y => E.radius (t,y)) (Icc V V₀) := by
      intro y hy
      rw [Function.comp_apply,← hXL _ (hMap hy),hER]
      exact (hTrace _ ⟨hL.le.trans hy.1,hy.2⟩).1
    have hxi : HasDerivWithinAt (fun y => (XL y).1) (derivWithin (fun y => (XL y).1) (Icc t X) ξ)
        (Icc t X) (K x) := by rw [hKx]; exact (hDiff ξ hξ).hasDerivWithinAt
    have hdx := (hxi.comp x (hJ x).1.hasDerivWithinAt hMap).congr (fun y hy => (hEq hy).symm) (hEq hxV).symm
    have hline : HasDerivWithinAt (fun y : ℝ => (t,y)) (0,1) (Icc V V₀) x := by
      simpa using (hasDerivWithinAt_const x (Icc V V₀) t).prodMk (hasDerivWithinAt_id x (Icc V V₀))
    have hr := (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone x hxV)).hasFDerivWithinAt
    have hh := (uniqueDiffOn_Icc hVtop x hxV).eq_deriv _ hdx
      (hr.comp_hasDerivWithinAt x hline E.cone)
    exact pos_of_mul_pos_left (hh.symm ▸ E.dRadius_pos x hxV) (hJ x).2.le

end CriticalCollapse.BnChainA
