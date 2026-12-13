module

public import CriticalCollapse.Proofs.RrChainC.FirstStripGammaQuadrature

@[expose] public section

namespace CriticalCollapse.Prio12
open Set MeasureTheory DoubleNull Riixi300

/-- RR-64-B1 (RR-64-B §3.3, L.1586–1589). The exact inverse lapse
quadrature on any horizontal segment of one covered nondegenerate
closed past. The within-derivative is taken on that common past,
including when the evaluation point is itself on the matching curve. -/
theorem rr64b1_closedLapseQuadrature {c Λ uIn u₀ v₀ : ℝ}
    (hc₀ : 0 < c^2) (hc₁ : c^2 < 1) (hΛ : Λ < 0)
    (hCorner : (u₀,v₀) ∈ regionII c Λ uIn) (hWide : u₀ < uCurve c Λ v₀)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} :
    let E := regionIIBootXi c Λ uIn u₀ v₀
    let α := alphaC c
    let γ := Model2.renormLapse D Ω r
    let γC := fun t => γ (t,vCurve c Λ t)
    let ξ := fun q : ℝ × ℝ => γ q / γC q.1
    let I := fun q : ℝ × ℝ =>
      (ξ q-1)*|q.1|^(1-α) - (c^2+α)/|q.1| -
        partialU E (fun p => Real.log (ξ p)) q
    E ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ →
    (∀ q ∈ E, 0 < r q) → (∀ q ∈ E, 0 < partialV D r q) →
    ∀ {u v : ℝ}, (u,v) ∈ E →
    let s := uCurve c Λ v
    let J := fun x => ∫ t in s..x, -I (t,v)
    let L := Real.log (γC u / RiiX2.curveGamma |Λ| α u)
    ContinuousOn J (Icc u s) ∧
      Real.exp L / γ (u,v) =
        (4:ℝ)^(2*c^2-1/2) * (|v|^(c^2)/|u|^(c^2)) *
          Real.exp ((|s|^(2-α)-|u|^(2-α))/(2-α)-J u) -
        |Λ|/4 * ∫ t in s..u, (|t|^(c^2+1)/|u|^(c^2)) *
          Real.exp ((|t|^(2-α)-|u|^(2-α))/(2-α)+J t-J u) := by
  intro E α γ γC ξ I hSub hSol hRadius hSlope u v hp s J L
  have hcn := sq_pos_iff.mp hc₀
  have hu := hp.1.2.1
  have hv := hp.1.2.2.2
  have hus : u ≤ s := (xi_vCurve_le_iff_le_uCurve hcn hΛ hu hv).1 hp.1.2.2.1
  have hLine : MapsTo (fun t : ℝ => (t,v)) (Icc u s) E := fun _ ht =>
    A3g306.mem_regionIIBootXi_slice hcn hΛ hCorner hp ⟨hp.2.1.trans ht.1,ht.2⟩
  obtain ⟨_,hγ,hγC,hξ,_,_,_,hξC⟩ :=
    regionIIBootXi_xi_contDiffOn hcn hΛ hCorner D Ω r φ hSub hSol hSlope
  have hUnique := (regionIIBootXi_calculus hcn hΛ hCorner hWide).1
  have hLog : ContDiffOn ℝ 1 (fun q => Real.log (ξ q)) E :=
    hξC.log (fun q hq => (hξ q hq).ne')
  have hPowers : ContinuousOn (fun p : ℝ × ℝ => |p.1|^(1-α)) E :=
    continuousOn_fst.abs.rpow_const (fun _ hp => Or.inl (abs_ne_zero.mpr hp.1.2.1.ne))
  have hRatio : ContinuousOn (fun p : ℝ × ℝ => (c^2+α)/|p.1|) E :=
    continuousOn_const.div continuousOn_fst.abs (fun _ hp => abs_ne_zero.mpr hp.1.2.1.ne)
  have hCont : ContinuousOn I E :=
    (((hξC.continuousOn.sub continuousOn_const).mul hPowers).sub hRatio).sub
      (contDiffOn_partialU (n := 0) hLog hUnique).continuousOn
  have hIC : ContinuousOn (fun t => I (t,v)) (Icc u s) :=
    hCont.comp (continuousOn_id.prodMk continuousOn_const) hLine
  have hExact := riiXi_exact_equations hcn hΛ hCorner hWide D Ω r φ hSub hSol hRadius hSlope
  have hγu := hγ (u,v) hp
  have hγCu := hγC (u,v) hp
  have hModel : 0 < RiiX2.curveGamma |Λ| α u := by
    unfold RiiX2.curveGamma
    exact mul_pos (div_pos (by norm_num) (abs_pos.mpr hΛ.ne))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  have hDerivative (t : ℝ) (ht : t ∈ Icc u s) :
      HasDerivWithinAt (fun x => ξ (x,v))
        (RiiX2.gfCoefficient (c^2) (RiiX2.regionAlpha (c^2))
          (fun x => I (x,v)) (fun x => ξ (x,v)) t * ξ (t,v)) (Icc u s) t := by
    have htE := hLine ht
    have hEmb : HasDerivWithinAt (fun x : ℝ => (x,v)) ((1:ℝ),0) (Icc u s) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)
    have hDeriv : HasDerivWithinAt (fun x => ξ (x,v)) (partialU E ξ (t,v)) (Icc u s) t := by
      have hd := (hξC.differentiableOn (by norm_num)) _ htE
      simpa [partialU, Function.comp_def] using
        hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hEmb hLine
    have hChain : partialU E ξ (t,v) = ξ (t,v) * partialU E (fun p => Real.log (ξ p)) (t,v) :=
      (hExact (t,v) htE).2.2.2.2.2.2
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
    have hγs := hγ (s,v) (hLine ⟨hus,le_rfl⟩)
    have hvs : vCurve c Λ s = v := Riid288.vCurve_uCurve hc₀ hΛ hv
    dsimp only [ξ,γC]
    rw [hvs,div_self hγs.ne']
  have hIdentity := (CompRem183.sliceFormulas (I := fun t => I (t,v)) (f := fun t => ξ (t,v))
    (a := u) (u := u) hΛ hc₀ hc₁ hv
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
  refine ⟨hJC,?_⟩
  have hAlpha : RiiX2.regionAlpha (c^2) = α := rfl
  rw [hAlpha] at hIdentity
  rw [← hIdentity]
  dsimp only [L,ξ]
  rw [Real.exp_log (div_pos hγCu hModel)]
  field_simp [hγCu.ne',hγu.ne',hModel.ne']
  rfl

end CriticalCollapse.Prio12
