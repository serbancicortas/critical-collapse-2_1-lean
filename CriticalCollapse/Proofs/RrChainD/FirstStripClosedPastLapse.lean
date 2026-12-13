module

public import CriticalCollapse.Proofs.A3g306.Main
public import CriticalCollapse.Proofs.Rii283.JBootstrap
public import CriticalCollapse.Proofs.Rii283.XiRegularity
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr
public import CriticalCollapse.Proofs.RrChainC.FirstStripGammaQuadrature
public import CriticalCollapse.Proofs.RrChainD.FirstStripClosedPastXi

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set MeasureTheory DoubleNull Riixi300

/-- RR-64-B1 (RR64B-CLOSE §3.3, source L.1575–1580). The normalized
lapse error on a physical bootstrap rectangle has the source vertical
majorant with a uniform coefficient. Here K bounds the matching curve
coefficient, and M bounds both the radius error and the lapse comparison. -/
theorem rr64b1_closedPastLapseError {c Λ uIn t u v A M K : ℝ}
    (hc₀ : 3/4 ≤ c^2) (hc₁ : c^2 < 1) (hΛ : Λ < 0)
    (hA : 0 < A) (hM : 0 < M) (hK : Riid288.curveK c Λ ≤ K)
    (ht : t < 0) (hIn : uIn < t)
    (hp : (u,v) ∈ regionII c Λ uIn)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSub : regionIIBootXi c Λ uIn u v ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hU : MapsTo Prod.fst D (Icc uIn t))
    (hCurve : MapsTo (fun x => (x,vCurve c Λ x)) (Icc uIn t) D)
    (hCurveSlope : ∀ x ∈ Icc uIn t, 0 < partialV D r (x,vCurve c Λ x))
    (hTrace : ∀ x ∈ Icc uIn t, let v := vCurve c Λ x
      |(Model2.renormDvPhi D r φ (x,v))^2 * partialV D r (x,v) -
          (c^2 / |v|)| ≤ A*(|x|^(2-alphaC c)*|v|^(-1:ℝ)) ∧
      |r (x,v)-(v-x)/2| ≤ A*|x|^(3:ℕ) ∧
      |Real.log (Ω (x,v) / partialV D r (x,v)) -
        (Real.log 2 - 2 * c^2 * Real.log (4 * Real.sqrt (v/x)))| ≤ A*|x|^(2-alphaC c))
    (hRadius : ∀ q ∈ regionIIBootXi c Λ uIn u v, 0 < r q)
    (hSlope : ∀ q ∈ regionIIBootXi c Λ uIn u v, 0 < partialV D r q) :
    let E := regionIIBootXi c Λ uIn u v
    let α := alphaC c
    let γ := Model2.renormLapse D Ω r
    let γC := fun t => γ (t,vCurve c Λ t)
    let ξ := fun q : ℝ × ℝ => γ q / γC q.1
    let I := fun q : ℝ × ℝ =>
      (ξ q-1)*|q.1|^(1-α) - (c^2+α)/|q.1| -
        partialU D (fun p => Real.log (ξ p)) q
    let N := M*|Λ|/2+1
    let CI := max (3*A+2*A*N+4*(max M (K/2+A))*N) (max (|Λ|/2) 1)
    (∀ q ∈ E, |q.1| ≤ 1 ∧ A*|q.1|^(2-α) ≤ 1/4 ∧
      |r q-|q.1|/2| ≤ M*|q.1|^(c^2+2) ∧
      γ q ≤ M*(|q.2|^(c^2)*|q.1|^(-c^2)+|q.1|^2)⁻¹) →
    ContinuousOn I E ∧
      ∀ q ∈ E, |I q| ≤ CI * (|q.1|^(1-α) +
        ∫ w in vCurve c Λ q.1..q.2,
          (Ω (q.1,w) + |partialU D φ (q.1,w)*partialV D φ (q.1,w)|)) := by
  intro E α γ γC ξ I N CI hBoot
  have hcPos : 0 < c^2 := (by norm_num : (0:ℝ) < 3/4).trans_le hc₀
  have hcn := sq_pos_iff.mp hcPos
  have hK₀ := Riid288.curveK_pos c hΛ
  have hExact := rr64b1_closedPastXiEquations hcn hΛ ht hIn hp D Ω r φ
    hSub hSol hU hCurve hCurveSlope hRadius hSlope
  refine ⟨(rr64b1_closedPastXiRegularity hcn hΛ ht hIn hp D Ω r φ
      hSub hSol hU hCurve hCurveSlope hRadius hSlope).2,?_⟩
  intro q hq
  obtain ⟨hγ,hγC,_,_,_,hEq,_⟩ := hExact q hq
  obtain ⟨hunit,hsmall,hr,hupper⟩ := hBoot q hq
  have hu := hq.1.2.1
  have hX : 0 < |q.1| := abs_pos.mpr hu.ne
  let vC := vCurve c Λ q.1
  let k := Riid288.curveK c Λ*(c^2+2)*|q.1|^(c^2+1)
  let θ := Model2.renormDvPhi D r φ
  have hk : 0 < k := by dsimp only [k]; positivity
  have hvC : vC = -(Riid288.curveK c Λ*|q.1|^(c^2+2)) := Riid288.vCurve_eq hcPos q.1
  have hkVal : k * |-(Riid288.curveK c Λ*|q.1|^(c^2+2))|⁻¹ = (c^2+2)*|q.1|⁻¹ := by
    have hpw : |q.1|^(c^2+2) = |q.1|^(c^2+1)*|q.1| := by
      calc
        _ = |q.1|^((c^2+1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hX,Real.rpow_one]
    rw [abs_neg,abs_of_pos (mul_pos hK₀ (Real.rpow_pos_of_pos hX _)), hpw]
    dsimp only [k]
    field_simp [hK₀.ne',(Real.rpow_pos_of_pos hX (c^2+1)).ne',hX.ne']
  have hkSq : k * (c^2 / |-(Riid288.curveK c Λ*|q.1|^(c^2+2))|) =
      (c^2+c^2*(c^2+1))/|q.1| := by
    rw [← hvC]
    exact vCurve_deriv_mul_csq_div hcn hΛ hu
  have hDataC := hTrace q.1 (hU (hSub hq))
  have hTheta : |θ (q.1,vC)^2 * partialV D r (q.1,vC) - (c^2 / |vC|)| ≤
      A*(|q.1|^(2-α)*|vC|^(-1:ℝ)) := hDataC.1
  have hModel : 0 < 4*|Λ|⁻¹*|q.1|^(-α) :=
    mul_pos (mul_pos (by norm_num) (inv_pos.mpr (abs_pos.mpr hΛ.ne)))
      (Real.rpow_pos_of_pos hX _)
  have hLog : |Real.log (γC q.1/(4*|Λ|⁻¹*|q.1|^(-α)))| ≤ A*|q.1|^(2-α) := by
    rw [Real.log_div hγC.ne' hModel.ne',← curveC_log_gamma_exact hcPos hΛ hu]
    exact hDataC.2.2
  have hrC : |r (q.1,vC)-(vC-q.1)/2| ≤ A*|q.1|^(3:ℕ) := hDataC.2.1
  rw [hvC] at hTheta hrC
  obtain ⟨_,_,hBound⟩ := riiXi_point_bounds hc₀ hc₁ hA hM hK₀
    (abs_pos.mpr hΛ.ne) hu hunit hk hγ hγC hsmall hkVal hkSq hTheta hLog hr hrC hupper
  let F := fun w => γ (q.1,w)*partialV D r (q.1,w) +
    |partialU D φ (q.1,w)*partialV D φ (q.1,w)|
  obtain ⟨hInt,hInt₀⟩ := riiXi_integral_error_bound hcn hΛ hp D Ω r φ hSub hSol hSlope q hq
  let Q := ∫ w in vC..q.2, ((Λ/2)*γ (q.1,w)*partialV D r (q.1,w) -
    partialU D φ (q.1,w)*partialV D φ (q.1,w))
  let X := k* (θ (q.1,vC)^2*partialV D r (q.1,vC))-(c^2+α)/|q.1|
  let Y := (ξ q-1)*|q.1|^(1-α)-(|Λ|/2)*γC q.1*(r q*ξ q-r (q.1,vC))
  have hI : I q = X+Y-Q := by dsimp [I,X,Y,Q,k,vC]; rw [hEq]; ring
  have hB : |X|+|Y| ≤
      (A*(c^2+2)+2*A*N+4*(max M (Riid288.curveK c Λ/2+A))*N)*|q.1|^(1-α) := by
    simpa only [X,Y,N,α,alphaC,ξ,γC,vC,γ,hvC,mul_assoc,add_assoc] using hBound
  have hThree : c^2+2 ≤ 3 := by linarith only [hc₁]
  have hKHalf : Riid288.curveK c Λ/2+A ≤ K/2+A := by linarith only [hK]
  have hCoeff : A*(c^2+2)+2*A*N+4*(max M (Riid288.curveK c Λ/2+A))*N ≤ CI :=
    (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hThree hA.le) le_rfl)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (max_le_max le_rfl hKHalf) (by norm_num))
        (by dsimp only [N]; positivity))).trans ((by rw [mul_comm A (3:ℝ)]; exact le_max_left _ _) :
          A*3+2*A*N+4*(max M (K/2+A))*N ≤ CI)
  have hB' := hB.trans (mul_le_mul_of_nonneg_right hCoeff (by positivity))
  have hInt' : |Q| ≤ CI*(∫ w in vC..q.2, F w) :=
    hInt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hInt₀)
  have hFB : (∫ w in vC..q.2, F w) =
      ∫ w in vCurve c Λ q.1..q.2,
        (Ω (q.1,w)+|partialU D φ (q.1,w)*partialV D φ (q.1,w)|) := by
    apply intervalIntegral.integral_congr
    have hw : vC ≤ q.2 := hq.1.2.2.1
    rw [uIcc_of_le hw]
    intro w hW
    have hUS := (xi_vCurve_le_iff_le_uCurve hcn hΛ hu hq.1.2.2.2).1 hw
    have hW' := mem_regionIIBootXi_of_segment hcn hΛ hp.2.2.2 hq ⟨le_rfl,hUS⟩ hW
    simp only [F,γ,Model2.renormLapse,div_mul_cancel₀ _ (hSlope _ hW').ne']
  rw [← hFB,hI,mul_add]
  linarith only [abs_sub (X+Y) Q,abs_add_le X Y,hB',hInt']

/-- RR-64-B1 (RR64B-CLOSE §3.3, source L.1586–1589). The exact
inverse-lapse quadrature holds for the real similarity parameter on
the physical bootstrap rectangle, including a degenerate curve corner.
The logarithmic trace error is controlled by the standing data constant. -/
theorem rr64b1_closedPastLapseQuadrature {c Λ uIn t u v A : ℝ}
    (hc₀ : 0 < c^2) (hc₁ : c^2 < 1) (hΛ : Λ < 0)
    (hEnd : t < 0) (hIn : uIn < t)
    (hp : (u,v) ∈ regionII c Λ uIn)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSub : regionIIBootXi c Λ uIn u v ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hU : MapsTo Prod.fst D (Icc uIn t))
    (hCurve : MapsTo (fun x => (x,vCurve c Λ x)) (Icc uIn t) D)
    (hCurveSlope : ∀ x ∈ Icc uIn t, 0 < partialV D r (x,vCurve c Λ x))
    (hTrace : ∀ x ∈ Icc uIn t, let v := vCurve c Λ x
      |Real.log (Ω (x,v) / partialV D r (x,v)) -
        (Real.log 2 - 2 * c^2 * Real.log (4 * Real.sqrt (v/x)))| ≤ A*|x|^(2-alphaC c))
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
  have hExact := rr64b1_closedPastXiEquations hcn hΛ hEnd hIn hp D Ω r φ
    hSub hSol hU hCurve hCurveSlope hRadius hSlope
  have hCont : ContinuousOn I (regionIIBootXi c Λ uIn u v) :=
    (rr64b1_closedPastXiRegularity hcn hΛ hEnd hIn hp D Ω r φ
      hSub hSol hU hCurve hCurveSlope hRadius hSlope).2
  have hIC := hCont.comp (continuousOn_id.prodMk continuousOn_const) hLine
  have hγu : 0 < γ (u,v) := (hExact _ hcorner).1
  have hγCu : 0 < γC u := (hExact _ hcorner).2.1
  have hModel : 0 < RiiX2.curveGamma |Λ| α u := by
    unfold RiiX2.curveGamma
    exact mul_pos (div_pos (by norm_num) (abs_pos.mpr hΛ.ne))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  have hL : |L| ≤ A*|u|^(2-α) := by
    dsimp only [L]
    rw [Real.log_div hγCu.ne' hModel.ne']
    have hlog : Real.log 2 - 2*c^2 * Real.log (4*Real.sqrt (vCurve c Λ u/u)) =
        Real.log (RiiX2.curveGamma |Λ| α u) := by
      rw [curveC_log_gamma_exact hc₀ hΛ hu]
      simp only [RiiX2.curveGamma,div_eq_mul_inv,α]
    simpa only [γC,γ,Model2.renormLapse,hlog] using
      (hTrace u (hU (hSub hcorner)))
  have hDerivative (t : ℝ) (ht : t ∈ Icc u s) :
      HasDerivWithinAt (fun x => ξ (x,v))
        (RiiX2.gfCoefficient (c^2) (RiiX2.regionAlpha (c^2))
          (fun x => I (x,v)) (fun x => ξ (x,v)) t * ξ (t,v)) (Icc u s) t := by
    have htE := hLine ht
    have htD := hSub htE
    obtain ⟨_, hDiff, _, _⟩ := logXi_differentiableOnClosedPast hcn hEnd hSol hU hCurve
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

end CriticalCollapse.RrChainD
