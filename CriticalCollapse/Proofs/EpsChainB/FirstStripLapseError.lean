module

public import CriticalCollapse.Proofs.Rii283.XiRegularity
public import CriticalCollapse.Proofs.Rii283.JBootstrap
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr
public import CriticalCollapse.Proofs.A3g306.Main

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory DoubleNull Riixi300

/-- RR-64-B1 (RR64B-CLOSE §3.3, source L.1575–1580). The normalized
lapse error on a physical bootstrap rectangle has the source vertical
majorant with a uniform coefficient. Here K bounds the matching curve
coefficient, and M bounds both the radius error and the lapse comparison. -/
theorem firstStrip_realLapseError {c Λ uIn u v A M K : ℝ}
    (hc₀ : 3/4 ≤ c^2) (hc₁ : c^2 < 1) (hΛ : Λ < 0)
    (hA : 0 < A) (hM : 0 < M) (hK : Riid288.curveK c Λ ≤ K)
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
  have hExact := Rii283.Xi.riiXi_exact_equations hcn hΛ hp D Ω r φ
    hSub hSol hU hCurve hCurveSlope hRadius hSlope
  refine ⟨(Rii283.Xi.riiXi_regularity hcn hΛ hp D Ω r φ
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
  have hAt : (q.1,vC) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hq.1.1,hu⟩,rfl⟩
  have hDataC := hData _ hAt
  have hTheta : |θ (q.1,vC)^2 * partialV D r (q.1,vC) - (c^2 / |vC|)| ≤
      A*(|q.1|^(2-α)*|vC|^(-1:ℝ)) := hDataC.2.2.2.1
  have hModel : 0 < 4*|Λ|⁻¹*|q.1|^(-α) :=
    mul_pos (mul_pos (by norm_num) (inv_pos.mpr (abs_pos.mpr hΛ.ne)))
      (Real.rpow_pos_of_pos hX _)
  have hLog : |Real.log (γC q.1/(4*|Λ|⁻¹*|q.1|^(-α)))| ≤ A*|q.1|^(2-α) := by
    rw [Real.log_div hγC.ne' hModel.ne',← curveC_log_gamma_exact hcPos hΛ hu]
    exact hDataC.2.2.2.2.2.2.2
  have hrC : |r (q.1,vC)-(vC-q.1)/2| ≤ A*|q.1|^(3:ℕ) := hDataC.2.2.2.2.1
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

/-- RR-64-B1 (source L.1595–1597). The lapse part of the J majorant
has the quadratic radius weight uniformly for a real power parameter
whose gap 1-c² is bounded below. -/
theorem firstStrip_realLapseBulk {c Λ uIn u v H G T : ℝ}
    (hc₀ : 0 < c^2) (hc₁ : c^2 < 1) (hΛ : Λ < 0)
    (hH : 1 ≤ H) (hK : Riid288.curveK c Λ ≤ H)
    (hGap : (1-c^2)⁻¹ ≤ T) (hG : 0 ≤ G)
    (hp : (u,v) ∈ regionII c Λ uIn) (hu₁ : |u| ≤ 1)
    {Ω : ℝ × ℝ → ℝ}
    (hCont : ContinuousOn Ω (regionIIBootXi c Λ uIn u v))
    (hΩ : ∀ q ∈ regionIIBootXi c Λ uIn u v, Ω q ≤ G*|q.1|^(c^2)*|q.2|^(-c^2)) :
    (∫ t in u..uCurve c Λ v, ∫ w in vCurve c Λ t..v, Ω (t,w)) ≤ G*H*T*|u|^2 := by
  have hcn := sq_pos_iff.mp hc₀
  have hK₀ := Riid288.curveK_pos c hΛ
  have hT : 0 ≤ T := (inv_pos.mpr (sub_pos.mpr hc₁)).le.trans hGap
  have hu := hp.2.1
  have hv := hp.2.2.2
  let s := uCurve c Λ v
  have hs : s < 0 := xi_uCurve_neg_of_neg hcn hΛ hv
  have hus : u ≤ s := (xi_vCurve_le_iff_le_uCurve hcn hΛ hu hv).1 hp.2.2.1
  have hE : (u,v) ∈ regionIIBootXi c Λ uIn u v := ⟨hp,le_rfl,hus,le_rfl⟩
  have hLine := A3g306.mem_regionIIBootXi_slice hcn hΛ hp hE
  have hInt := (continuousOn_boot_vertical_integral hcn hΛ hp hus hCont).comp
    (continuousOn_id.prodMk continuousOn_const) hLine
  have hModel : (Riid288.curveK c Λ)^(1-c^2) ≤ H := calc
    _ ≤ H^(1-c^2) := Real.rpow_le_rpow hK₀.le hK (sub_nonneg.mpr hc₁.le)
    _ ≤ H^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by linarith only [hc₀])
    _ = H := Real.rpow_one H
  have hRow (t : ℝ) (ht : t ∈ Icc u s) :
      (∫ w in vCurve c Λ t..v, Ω (t,w)) ≤ G*H*T*|u| := by
    have ht₀ := ht.2.trans_lt hs
    have hX : 0 < |t| := abs_pos.mpr ht₀.ne
    have htU : |t| ≤ |u| := by rw [abs_of_neg ht₀,abs_of_neg hu]; exact neg_le_neg ht.1
    have hvc := (xi_vCurve_le_iff_le_uCurve hcn hΛ ht₀ hv).2 ht.2
    have hSlice : MapsTo (fun w => (t,w)) (Icc (vCurve c Λ t) v)
        (regionIIBootXi c Λ uIn u v) :=
      fun w hw => mem_regionIIBootXi_of_segment hcn hΛ hv hE ht hw
    have hPowCont := continuousOn_id.abs.rpow_const
      (s := Icc (vCurve c Λ t) v) (p := -c^2)
      (fun w hw => Or.inl (abs_ne_zero.mpr (hw.2.trans_lt hv).ne))
    have hPInt := (hPowCont.const_mul (G*|t|^(c^2))).intervalIntegrable_of_Icc (μ := volume) hvc
    have hΩInt := (hCont.comp (continuousOn_const.prodMk continuousOn_id) hSlice).intervalIntegrable_of_Icc
      (μ := volume) hvc
    have hMono := intervalIntegral.integral_mono_on hvc hΩInt hPInt (fun w hw => hΩ (t,w) (hSlice hw))
    rw [intervalIntegral.integral_const_mul] at hMono
    have hAbs : |vCurve c Λ t| = Riid288.curveK c Λ*|t|^(c^2+2) := by
      rw [Riid288.vCurve_eq hc₀,abs_neg,abs_of_pos (mul_pos hK₀ (Real.rpow_pos_of_pos hX _))]
    have hRpow : |t|^(c^2)*|vCurve c Λ t|^(1-c^2) =
        (Riid288.curveK c Λ)^(1-c^2)*|t|^(2-(c^2)^2) := by
      rw [hAbs,Real.mul_rpow hK₀.le (by positivity),← Real.rpow_mul hX.le,mul_left_comm,
        ← Real.rpow_add hX]
      congr 2
      ring
    calc
      _ ≤ G*|t|^(c^2)*(∫ w in vCurve c Λ t..v, |w|^(-c^2)) := hMono
      _ ≤ G*|t|^(c^2)*(|vCurve c Λ t|^(1-c^2)/(1-c^2)) :=
        mul_le_mul_of_nonneg_left
          (Riixi300.integral_abs_rpow_neg_le hc₀ hc₁ hvc hv).2 (by positivity)
      _ = G*(Riid288.curveK c Λ)^(1-c^2)*(1-c^2)⁻¹*|t|^(2-(c^2)^2) := by
        rw [div_eq_mul_inv, ← mul_assoc, mul_assoc G, hRpow]
        ring
      _ ≤ G*H*T*|u| := by
        have hNonneg := mul_nonneg (sub_nonneg.mpr hc₁.le) (show 0 ≤ 1+c^2 by positivity)
        have hExponent : 1 ≤ 2-(c^2)^2 := by nlinarith only [hNonneg]
        have htP := Real.rpow_le_rpow_of_exponent_ge hX (htU.trans hu₁) hExponent
        rw [Real.rpow_one] at htP
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hModel hG) hGap
          (inv_pos.mpr (sub_pos.mpr hc₁)).le (by positivity)) (htP.trans htU) (by positivity)
          (by positivity)
  have hMono := intervalIntegral.integral_mono_on hus
    (hInt.intervalIntegrable_of_Icc (μ := volume) hus) intervalIntegrable_const hRow
  calc
    _ ≤ ∫ _ in u..s, G*H*T*|u| := hMono
    _ = (s-u)*(G*H*T*|u|) := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]
    _ ≤ _ := by
      have hlen : s-u ≤ |u| := by rw [abs_of_neg hu]; linarith only [hs]
      calc
        _ ≤ |u| * (G*H*T*|u|) := mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = _ := by ring

/-- RR-64-B1, source L.1592–1605. The real-parameter J estimate follows
from the pointwise error majorant and the scalar product estimate,
using the derived quadratic lapse integral. T bounds the inverse
parameter gap, so the final coefficient is uniform in c. -/
theorem firstStrip_realPrimitiveBound {c Λ uIn u v H G T B CI : ℝ}
    (hc₀ : 0 < c^2) (hc₁ : c^2 < 1) (hΛ : Λ < 0)
    (hH : 1 ≤ H) (hK : Riid288.curveK c Λ ≤ H)
    (hGap : (1-c^2)⁻¹ ≤ T) (hG : 0 ≤ G) (hCI : 0 ≤ CI)
    (hp : (u,v) ∈ regionII c Λ uIn) (hu₁ : |u| ≤ 1)
    {Ω f I : ℝ × ℝ → ℝ} :
    let E := regionIIBootXi c Λ uIn u v
    let α := alphaC c
    ContinuousOn Ω E → ContinuousOn f E → ContinuousOn I E →
    (∀ q ∈ E, Ω q ≤ G*|q.1|^(c^2)*|q.2|^(-c^2)) →
    (∀ q ∈ E, |I q| ≤ CI*(|q.1|^(1-α) +
      ∫ w in vCurve c Λ q.1..q.2, (Ω (q.1,w)+f (q.1,w)))) →
    (∫ t in u..uCurve c Λ v, ∫ w in vCurve c Λ t..v, f (t,w)) ≤ B*|u|^(2-α) →
    |∫ t in uCurve c Λ v..u, -I (t,v)| ≤ CI*(T+G*H*T+B)*|u|^(2-α) := by
  intro E α hΩ hf hI hΩSize hISize hScalar
  have hcn := sq_pos_iff.mp hc₀
  have hu := hp.2.1
  have hv := hp.2.2.2
  let s := uCurve c Λ v
  have hs := xi_uCurve_neg_of_neg hcn hΛ hv
  have hus : u ≤ s := (xi_vCurve_le_iff_le_uCurve hcn hΛ hu hv).1 hp.2.2.1
  have hE : (u,v) ∈ E := ⟨hp,le_rfl,hus,le_rfl⟩
  have hLine := A3g306.mem_regionIIBootXi_slice hcn hΛ hp hE
  have hα : α < 2 := RiiX2.regionAlpha_lt_two hc₀ hc₁
  have hMain := Rii283.Xi.boundOnJ_bootstrap_majorant hcn hΛ hp hα hCI hI (hΩ.add hf)
    hISize hE
  have hΩInt : IntervalIntegrable (fun t => ∫ w in vCurve c Λ t..v, Ω (t,w)) volume u s :=
    ((continuousOn_boot_vertical_integral hcn hΛ hp hus hΩ).comp
    (continuousOn_id.prodMk continuousOn_const) hLine).intervalIntegrable_of_Icc (μ := volume) hus
  have hfInt : IntervalIntegrable (fun t => ∫ w in vCurve c Λ t..v, f (t,w)) volume u s :=
    ((continuousOn_boot_vertical_integral hcn hΛ hp hus hf).comp
    (continuousOn_id.prodMk continuousOn_const) hLine).intervalIntegrable_of_Icc (μ := volume) hus
  have hAdd : (∫ t in u..s, ∫ w in vCurve c Λ t..v, (Ω (t,w)+f (t,w))) =
      (∫ t in u..s, ∫ w in vCurve c Λ t..v, Ω (t,w)) +
      (∫ t in u..s, ∫ w in vCurve c Λ t..v, f (t,w)) := by
    rw [← intervalIntegral.integral_add hΩInt hfInt]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hus]
    intro t ht
    have hvc := (xi_vCurve_le_iff_le_uCurve hcn hΛ (ht.2.trans_lt hs) hv).2 ht.2
    have hSub : MapsTo (fun w => (t,w)) (Icc (vCurve c Λ t) v) E :=
      fun w hw => mem_regionIIBootXi_of_segment hcn hΛ hv hE ht hw
    exact intervalIntegral.integral_add
      ((hΩ.comp (continuousOn_const.prodMk continuousOn_id) hSub).intervalIntegrable_of_Icc hvc)
      ((hf.comp (continuousOn_const.prodMk continuousOn_id) hSub).intervalIntegrable_of_Icc hvc)
  change |∫ t in s..u, -I (t,v)| ≤
    CI*(|u|^(2-α)/(2-α)+(∫ t in u..s, ∫ w in vCurve c Λ t..v, (Ω (t,w)+f (t,w)))) at hMain
  rw [hAdd] at hMain
  have hβ : 0 < 2-α := sub_pos.mpr hα
  have hβGap : 1-c^2 ≤ 2-α := by
    change 1-c^2 ≤ 2-c^2*(c^2+1)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc₁.le) (show 0 ≤ 1+c^2 by positivity)]
  have hT : 0 ≤ T := (inv_pos.mpr (sub_pos.mpr hc₁)).le.trans hGap
  have hB : (2-α)⁻¹ ≤ T := (inv_anti₀ (sub_pos.mpr hc₁) hβGap).trans hGap
  have hPow : |u|^2 ≤ |u|^(2-α) := by
    rw [← Real.rpow_two]
    apply Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu.ne) hu₁
    exact sub_le_self _ (by dsimp only [α,alphaC]; positivity)
  have hΓ := (firstStrip_realLapseBulk hc₀ hc₁ hΛ hH hK hGap hG hp hu₁ hΩ hΩSize).trans
    (mul_le_mul_of_nonneg_left hPow (by positivity))
  calc
    _ ≤ CI*(|u|^(2-α)/(2-α)+((∫ t in u..s, ∫ w in vCurve c Λ t..v, Ω (t,w)) +
          ∫ t in u..s, ∫ w in vCurve c Λ t..v, f (t,w))) := hMain
    _ ≤ CI*(|u|^(2-α)*T+(G*H*T*|u|^(2-α)+B*|u|^(2-α))) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hB (by positivity)) (add_le_add hΓ hScalar)) hCI
    _ = _ := by ring

end CriticalCollapse.EpsChainB
