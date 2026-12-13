module

public import CriticalCollapse.Proofs.Rii283.XiRegularity
public import CriticalCollapse.Proofs.RrChainC.FirstStripGammaQuadrature

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory DoubleNull Riixi300

/-- RR-64-B1 (RR64B-CLOSE §3.3, source L.1586–1589). The exact
inverse-lapse quadrature holds for the real similarity parameter on
the physical bootstrap rectangle, including a degenerate curve corner.
The logarithmic trace error is controlled by the standing data constant. -/
theorem firstStrip_realLapseQuadrature {c Λ uIn u v A : ℝ}
    (hc₀ : 0 < c^2) (hc₁ : c^2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSub : regionIIBootXi c Λ uIn u v ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hData : HasCurveCData c Λ uIn D A Ω r φ)
    (hU : MapsTo Prod.fst D (Ico uIn 0))
    (hCurve : MapsTo (fun t => (t,vCurve c Λ t)) (Ico uIn 0) D)
    (hCurveSlope : ∀ t ∈ Ico uIn 0, 0 < partialV D r (t,vCurve c Λ t))
    (hRadius : ∀ q ∈ regionIIBootXi c Λ uIn u v, 0 < r q)
    (hSlope : ∀ q ∈ regionIIBootXi c Λ uIn u v, 0 < partialV D r q) :
    let α := alphaC c
    let γ := Model2.renormLapse D Ω r
    let γC := fun t => γ (t,vCurve c Λ t)
    let ξ := fun q : ℝ × ℝ => γ q / γC q.1
    let I := fun q : ℝ × ℝ =>
      (ξ q-1)*|q.1|^(1-α) - (c^2+α)/|q.1| -
        partialU D (fun p => Real.log (ξ p)) q
    let s := uCurve c Λ v
    let J := fun x => ∫ t in s..x, -I (t,v)
    let L := Real.log (γC u / RiiX2.curveGamma |Λ| α u)
    ContinuousOn J (Icc u s) ∧ |L| ≤ A*|u|^(2-α) ∧
      Real.exp L / γ (u,v) =
        (4:ℝ)^(2*c^2-1/2) * (|v|^(c^2)/|u|^(c^2)) *
          Real.exp ((|s|^(2-α)-|u|^(2-α))/(2-α)-J u) -
        |Λ|/4 * ∫ t in s..u, (|t|^(c^2+1)/|u|^(c^2)) *
          Real.exp ((|t|^(2-α)-|u|^(2-α))/(2-α)+J t-J u) := by
  intro α γ γC ξ I s J L
  have hcn := sq_pos_iff.mp hc₀
  have hu := hp.2.1
  have hv := hp.2.2.2
  have hus : u ≤ s := (xi_vCurve_le_iff_le_uCurve hcn hΛ hu hv).1 hp.2.2.1
  have hcorner : (u,v) ∈ regionIIBootXi c Λ uIn u v := ⟨hp,le_rfl,hus,le_rfl⟩
  have hLine := A3g306.mem_regionIIBootXi_slice hcn hΛ hp hcorner
  have hExact := Rii283.Xi.riiXi_exact_equations hcn hΛ hp D Ω r φ
    hSub hSol hU hCurve hCurveSlope hRadius hSlope
  have hCont : ContinuousOn I (regionIIBootXi c Λ uIn u v) :=
    (Rii283.Xi.riiXi_regularity hcn hΛ hp D Ω r φ
      hSub hSol hU hCurve hCurveSlope hRadius hSlope).2
  have hIC := hCont.comp (continuousOn_id.prodMk continuousOn_const) hLine
  have hγu : 0 < γ (u,v) := (hExact _ hcorner).1
  have hγCu : 0 < γC u := (hExact _ hcorner).2.1
  have hModel : 0 < RiiX2.curveGamma |Λ| α u := by
    unfold RiiX2.curveGamma
    exact mul_pos (div_pos (by norm_num) (abs_pos.mpr hΛ.ne))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  have hTrace : (u,vCurve c Λ u) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1,hu⟩,rfl⟩
  have hL : |L| ≤ A*|u|^(2-α) := by
    dsimp only [L]
    rw [Real.log_div hγCu.ne' hModel.ne']
    have hlog : Real.log 2 - 2*c^2 * Real.log (4*Real.sqrt (vCurve c Λ u/u)) =
        Real.log (RiiX2.curveGamma |Λ| α u) := by
      rw [curveC_log_gamma_exact hc₀ hΛ hu]
      simp only [RiiX2.curveGamma,div_eq_mul_inv,α]
    simpa only [γC,γ,Model2.renormLapse,hlog] using
      (hData _ hTrace).2.2.2.2.2.2.2
  have hDerivative (t : ℝ) (ht : t ∈ Icc u s) :
      HasDerivWithinAt (fun x => ξ (x,v))
        (RiiX2.gfCoefficient (c^2) (RiiX2.regionAlpha (c^2))
          (fun x => I (x,v)) (fun x => ξ (x,v)) t * ξ (t,v)) (Icc u s) t := by
    have htE := hLine ht
    have htD := hSub htE
    obtain ⟨_, hDiff, _, _⟩ := Rii283.Xi.logXi_differentiable hcn hSol hU hCurve
      hCurveSlope htD (hSlope _ htE)
    have hEmb : HasDerivWithinAt (fun x : ℝ => (x,v)) ((1:ℝ),0) (Icc u s) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)
    have hDeriv : HasDerivWithinAt (fun x => ξ (x,v)) (partialU D ξ (t,v)) (Icc u s) t := by
      simpa [partialU, Function.comp_def] using
        hDiff.hasFDerivWithinAt.comp_hasDerivWithinAt t hEmb (fun x hx => hSub (hLine hx))
    have hChain := (hExact (t,v) htE).2.2.2.2.2.2
    change partialU D ξ (t,v) = ξ (t,v) * partialU D (fun p => Real.log (ξ p)) (t,v) at hChain
    rw [hChain] at hDeriv
    convert hDeriv using 1
    unfold RiiX2.gfCoefficient
    change |t|⁻¹ * ((ξ (t,v)-1)*|t|^(2-α)-c^2-α- |t| * I (t,v)) * ξ (t,v) = _
    have htAbs : 0 < |t| := abs_pos.mpr htE.1.2.1.ne
    have hPow : |t|^(2-α) = |t| * |t|^(1-α) := by
      calc
        _ = |t|^(1+(1-α)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add htAbs, Real.rpow_one]
    conv_lhs => rw [hPow]
    dsimp only [I]
    field_simp [htAbs.ne']
    ring
  have hsEq : s = RiiX2.curveU |Λ| (c^2) v := A3g306.uCurve_eq_curveU hc₀ hΛ v
  have hsOne : ξ (s,v) = 1 := by
    have hγs := (hExact (s,v) (hLine ⟨hus,le_rfl⟩)).1
    have hvs : vCurve c Λ s = v := Riid288.vCurve_uCurve hc₀ hΛ hv
    dsimp only [ξ,γC]
    rw [hvs,div_self hγs.ne']
  have hIdentity := (CompRem183.sliceFormulas (a := u) (u := u) hΛ hc₀ hc₁ hv
    (hsEq ▸ hIC.integrableOn_Icc) (hsEq ▸ hDerivative) (hsEq ▸ hsOne)
    ⟨le_rfl,hsEq ▸ hus⟩).1
  rw [← hsEq] at hIdentity
  have hJID (x : ℝ) : RiiX2.errorPrimitive (fun t => I (t,v)) s x = J x := by
    dsimp only [RiiX2.errorPrimitive,J]
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_symm x s,neg_neg]
  simp_rw [hJID] at hIdentity
  have hICint := hIC.intervalIntegrable_of_Icc (μ := volume) hus
  have hJC : ContinuousOn J (Icc u s) :=
    uIcc_of_le hus ▸ intervalIntegral.continuousOn_primitive_interval' hICint.neg right_mem_uIcc
  refine ⟨hJC,hL,?_⟩
  have hAlpha : RiiX2.regionAlpha (c^2) = α := rfl
  rw [hAlpha] at hIdentity
  rw [← hIdentity]
  dsimp only [L,ξ]
  rw [Real.exp_log (div_pos hγCu hModel)]
  field_simp [hγCu.ne',hγu.ne',hModel.ne']

end CriticalCollapse.EpsChainB
