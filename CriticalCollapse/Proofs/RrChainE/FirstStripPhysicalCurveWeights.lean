module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyDomain
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangleRestriction
public import CriticalCollapse.Proofs.RrChainE.FirstStripPrescribedEnergy
public import CriticalCollapse.Proofs.RrChainE.FirstStripCurveTrace

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps DoubleNull MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2 and 2.6).
The magnitude of the actual inverse matching trace obeys every power
comparison in the outgoing flux estimate. The upper bound by the incoming
magnitude follows by reducing the cone width before choosing epsilon. -/
theorem rr64c1_physicalCurveWeights {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := Elem.b0c n
    let a := c^2
    let beta := (a+2)*(1-a)
    ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∃ K > 0, ∃ k > 0, ∃ kV > 0,
    ∀ {uIn eps : ℝ}, 0 < eps → eps ≤ 1/16 → uIn < sourceConeCutoff eps →
      |uIn| ≤ U₀ →
      ∀ p ∈ RiiEps.firstStripSourceDomain n Λ uIn eps,
        let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
        let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
        let s := Function.invFunOn t (Icc p.1 b)
        |t p.1| ≤ K*|p.1|^beta ∧
        ContinuousOn (fun y => |s y|) (Icc (t p.1) p.2) ∧
        ∀ y ∈ Icc (t p.1) p.2, k*|y|^(1/beta) ≤ |s y| ∧ |s y| ≤ |p.1| ∧
          kV*|s y|^(a+2) ≤ |y|^(2*(n : ℝ)) ∧ |y|^(2*(n : ℝ)) ≤ |s y| := by
  intro c a beta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < n := by omega
  have ha := Elem.b0Par_c_sq n hn
  have ha₀ : 0 ≤ a := sq_nonneg _
  have ha' : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    change (Elem.b0c n)^2 = _
    rw [ha]
    field_simp
  obtain ⟨K,hK,k,hk,hWidths⟩ := rr64c1_triangleCurveWidths hn hΛ
  obtain ⟨KL,hKL,KH,hKH,hCurve⟩ := rr64c1_prescribedCurveWidth hn hΛ
  let W := KH^(2*(n : ℝ))
  have hW : 0 < W := Real.rpow_pos_of_pos hKH _
  let U₀ := min 1 W⁻¹
  have hU₀ : U₀ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min zero_lt_one (inv_pos.mpr hW),min_le_left _ _⟩
  refine ⟨U₀,hU₀,K,hK,k,hk,KL^(2*(n : ℝ)),by positivity,?_⟩
  intro uIn eps he he₁ hIn huIn p hp t b s
  have heLt : eps < 1 := he₁.trans_lt (by norm_num)
  have hEnd : sourceConeCutoff eps < 0 := Elem.uEps_neg he
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (Elem.b0Par_c_pos n hn).ne'
  obtain ⟨hub,hbEnd,hAt,_,_,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hp
  change t b = p.2 at hAt
  have hb := hbEnd.trans_lt hEnd
  have hpNeg := hub.trans_lt hb
  have hpIn : uIn ≤ p.1 := hp.1
  have hpAbs : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hpNeg,abs_of_neg (hIn.trans hEnd)]
    exact neg_le_neg hpIn
  have hpLo : -1 ≤ p.1 := by
    have h := (hpAbs.trans huIn).trans hU₀.2
    rw [abs_of_neg hpNeg] at h
    linarith only [h]
  obtain ⟨hWidth,hSlice⟩ := hWidths he he₁ hpLo hub hbEnd
  obtain ⟨htc,hsc,_,hs,_,_,_,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hub hb
  rw [← hAt]
  refine ⟨hWidth,hsc.abs,?_⟩
  intro y hy
  have hx : s y ∈ Icc p.1 b := hs hy
  have hx₀ : s y < 0 := hx.2.trans_lt hb
  have hU : 0 < |s y| := abs_pos.mpr hx₀.ne
  have hAbs : |s y| ≤ |p.1| := by
    rw [abs_of_neg hx₀,abs_of_neg hpNeg]
    exact neg_le_neg hx.1
  have hSmall : |s y| ≤ U₀ := (hAbs.trans hpAbs).trans huIn
  have hMono : MonotoneOn t (Icc p.1 b) := by
    intro x _ z hz hxz
    exact (rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hxz (hz.2.trans_lt hb)).2.2.1
  have hPre : y ∈ t '' Icc p.1 b := by
    rwa [htc.continuousOn.image_Icc_of_monotoneOn hub hMono]
  have hY : t (s y) = y := Function.invFunOn_eq hPre
  obtain ⟨hLower,hUpper⟩ := hCurve ha' he he₁ ⟨hpLo.trans hx.1,hx.2.trans hbEnd⟩
  have hYAbs : |y| = |NCData.vCurveEps c Λ eps (s y)|^(1/(2*(n : ℝ))) := by
    simpa only [t,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      using congrArg abs hY.symm
  rw [← hYAbs] at hLower hUpper
  have hPowers {A : ℝ} (hA : 0 ≤ A) :
      (A*|s y|^((a+2)/(2*(n : ℝ))))^(2*(n : ℝ)) = A^(2*(n : ℝ))*|s y|^(a+2) := by
    rw [Real.mul_rpow hA (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le]
    congr 2
    field_simp
  have hlo := Real.rpow_le_rpow (show 0 ≤ KL*|s y|^((a+2)/(2*(n : ℝ))) by positivity)
    hLower (show 0 ≤ 2*(n : ℝ) by positivity)
  have hhi := Real.rpow_le_rpow (abs_nonneg y) hUpper (show 0 ≤ 2*(n : ℝ) by positivity)
  rw [hPowers hKL.le] at hlo
  rw [hPowers hKH.le] at hhi
  refine ⟨(hSlice y hy).trans_eq (abs_of_neg hx₀).symm,hAbs,hlo,hhi.trans ?_⟩
  have hPower : |s y|^(a+1) ≤ |s y| := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hU (hSmall.trans hU₀.2)
        (show 1 ≤ a+1 by linarith only [ha₀])
  have hInv : W*|s y|^(a+1) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left
      (hPower.trans (hSmall.trans (min_le_right 1 W⁻¹))) hW.le
    rwa [mul_inv_cancel₀ hW.ne'] at h
  change W*|s y|^(a+2) ≤ |s y|
  rw [show a+2 = (a+1)+1 by ring, Real.rpow_add hU,Real.rpow_one,← mul_assoc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hInv hU.le

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.6).
The two curve fluxes on the actual first strip follow from the normalized
outgoing scalar traces and the incoming scalar difference. These
pointwise hypotheses are the inputs to the curve estimate. -/
theorem rr64c1_physicalCurveFluxes {n : ℕ} (hn : 4 ≤ n)
    {Λ eta CD Cmu Cp Cu : ℝ} (hΛ : Λ < 0)
    (heta : 0 < eta) (heta₁ : eta ≤ 1) (hCD : 0 ≤ CD) (hCmu : 0 ≤ Cmu) :
    ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∃ B₁ > 0, ∃ B₂ > 0,
    ∀ {uIn eps : ℝ} {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ 1/16 → uIn < sourceConeCutoff eps → |uIn| ≤ U₀ →
      let c := Elem.b0c n
      let D := firstStripSourceDomain n Λ uIn eps
      IsDoubleNullSolution 3 Λ D O r phi →
      IsDoubleNullSolution 3 Λ D OE rE phiE →
      ∀ p ∈ D,
        let a := c^2
        let theta := eta/(40*(n : ℝ))
        let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
        let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
        let s := Function.invFunOn t (Icc p.1 b)
        let mu := fun y : ℝ => ((1-a)/(1-(NCData.cEps c eps)^2))*
          |y|^(2*(n : ℝ)*((NCData.cEps c eps)^2-a))
        let J := fun y : ℝ => 2*(n : ℝ)*|y|^(2*(n : ℝ)*a)
        let pe := fun y => partialV D phiE (s y,y)/J y
        let p₀ := fun y => partialV D phi (s y,y)/J y
        let P := fun q => mu q.2*partialV D phiE q-(1-eps)*partialV D phi q
        let Q := fun q => partialU D phiE q-(1-eps)*partialU D phi q
        (∀ y ∈ Icc (t p.1) p.2,
          let w := |y|^(2*(n : ℝ))
          |pe y-(1-eps)*p₀ y| ≤ CD*eps*(|s y|^(a+1)*w^(-a)*(|s y|/w)^theta+
            |s y|^((3-a-2*a^2)/2-4*theta)) ∧
          |mu y-1| ≤ Cmu*eps*|s y|^(-theta) ∧
          |pe y| ≤ Cp*w^(-1/2 : ℝ)*|s y|^(-1/2 : ℝ)) →
        (∀ x ∈ Icc p.1 b,
          |Q (x,t x)| ≤ Cu*eps*|x|^(1+(a+1)/2-a*(a+1)-4*theta)) →
        (∫ y in t p.1..p.2, (P (s y,y))^2) ≤ B₁*eps^2*|p.1|^(a^2+2*a-1-4*theta) ∧
        (∫ x in p.1..b, |x|^a*(Q (x,t x))^2) ≤
          B₂*eps^2*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*theta) := by
  have hc := Elem.b0Par_c_sq n hn
  have hn₀ : 0 < n := by omega
  obtain ⟨U₀,hU₀,K,hK,k,hk,kV,hkV,hGeom⟩ := rr64c1_physicalCurveWeights hn hΛ
  obtain ⟨B,hB,hOut⟩ := rr64c1_matchingFluxFromPhysicalTrace
    (Cp := Cp) hn hc heta heta₁ hK hk hkV hCD hCmu
  refine ⟨U₀,hU₀,B+1,by linarith only [hB],Cu^2+1,by positivity,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ hIn hSmall c D hSol hSolE p hp
    a theta t b s mu J pe p₀ P Q hPTrace hQTrace
  have heLt := he₁.trans_lt (show (1/16 : ℝ) < 1 by norm_num)
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (Elem.b0Par_c_pos n hn).ne'
  obtain ⟨hub,hbEnd,hAt,hSub,_,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hp
  change t b = p.2 at hAt
  have hb := hbEnd.trans_lt (Elem.uEps_neg he)
  have hpNeg := hub.trans_lt hb
  have hpU : |p.1| ≤ 1 := by
    have hpIn : uIn ≤ p.1 := hp.1
    have hInNeg := hIn.trans (Elem.uEps_neg he)
    have h : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hpNeg,abs_of_neg hInNeg]
      exact neg_le_neg hpIn
    exact (h.trans hSmall).trans hU₀.2
  have hpLo : -1 ≤ p.1 := by rw [abs_of_neg hpNeg] at hpU; linarith only [hpU]
  obtain ⟨htc,hsc,hends,hs,ht,hNeg,_,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hub hb
  obtain ⟨hWidth,_,hPower⟩ := hGeom he he₁ hIn hSmall p hp
  have hMono : MonotoneOn t (Icc p.1 b) := by
    intro x _ z hz hxz
    exact (rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hxz (hz.2.trans_lt hb)).2.2.1
  have hST : MapsTo (fun y => (s y,y)) (Icc (t p.1) (t b)) D := by
    intro y hy
    have hPre : y ∈ t '' Icc p.1 b := by
      rwa [htc.continuousOn.image_Icc_of_monotoneOn hub hMono]
    exact hSub ⟨⟨hs hy,hy⟩,(Function.invFunOn_eq hPre).le⟩
  have hXT : MapsTo (fun x => (x,t x)) (Icc p.1 b) D := by
    intro x hx
    exact hSub ⟨⟨hx,ht hx⟩,(show t x ≤ t x from le_rfl)⟩
  have hPhi : ContDiffOn ℝ 2 phi D := hSol.2.2.2.2.1.of_le (by norm_num)
  have hPhiE : ContDiffOn ℝ 2 phiE D := hSolE.2.2.2.2.1.of_le (by norm_num)
  have hVS := (contDiffOn_partialV (n := 1) hPhi hSol.2.1).continuousOn.comp
    (hsc.prodMk continuousOn_id) hST
  have hVES := (contDiffOn_partialV (n := 1) hPhiE hSolE.2.1).continuousOn.comp
    (hsc.prodMk continuousOn_id) hST
  have hUX := (contDiffOn_partialU (n := 1) hPhi hSol.2.1).continuousOn.comp
    (continuousOn_id.prodMk htc.continuousOn) hXT
  have hUEX := (contDiffOn_partialU (n := 1) hPhiE hSolE.2.1).continuousOn.comp
    (continuousOn_id.prodMk htc.continuousOn) hXT
  have hMu : ContinuousOn mu (Icc (t p.1) (t b)) :=
    (continuousOn_id.abs.rpow_const (fun y hy => Or.inl (abs_pos.mpr (hNeg hy).ne).ne')).const_mul _
  have hPc : ContinuousOn (fun y => P (s y,y)) (Icc (t p.1) (t b)) :=
    (hMu.mul hVES).sub (hVS.const_mul _)
  have hQc : ContinuousOn (fun x => Q (x,t x)) (Icc p.1 b) :=
    hUEX.sub (hUX.const_mul _)
  have hPowB (y : ℝ) (hy : y ∈ Icc (t p.1) (t b)) :
      k*|y|^(1/((a+2)*(1-a))) ≤ |s y| ∧ |s y| ≤ |p.1| ∧
        kV*|s y|^(a+2) ≤ |y|^(2*(n : ℝ)) ∧ |y|^(2*(n : ℝ)) ≤ |s y| :=
    hPower y (hAt ▸ hy)
  rw [← hAt] at hPTrace ⊢
  have hNormalize : EqOn
      (fun y => 2*(n : ℝ)*|y|^(2*(n : ℝ)*a)*(mu y*pe y-(1-eps)*p₀ y))
      (fun y => P (s y,y)) (Icc (t p.1) (t b)) := by
    intro y hy
    have hJ : J y ≠ 0 := mul_ne_zero (by positivity : (2*(n : ℝ)) ≠ 0)
      (Real.rpow_pos_of_pos (abs_pos.mpr (hNeg hy).ne) _).ne'
    change J y*(mu y*pe y-(1-eps)*p₀ y) = P (s y,y)
    dsimp only [pe,p₀,P]
    field_simp
  have hOutC := hPc.congr hNormalize
  have hOutFlux := hOut (s := fun y => |s y|) hends (hNeg (right_mem_Icc.mpr hends)) (abs_pos.mpr hpNeg.ne)
    hpU he.le hWidth hsc.abs hOutC hPowB hPTrace
  have hInFlux := rr64c1_matchingCurveIncomingFlux hn heta heta₁ hc hub hb hpLo hQc hQTrace
  have hEq := intervalIntegral.integral_congr (μ := volume) (show EqOn
      (fun y => (2*(n : ℝ)*|y|^(2*(n : ℝ)*a)*(mu y*pe y-(1-eps)*p₀ y))^2)
      (fun y => (P (s y,y))^2) (uIcc (t p.1) (t b)) from by
    rw [uIcc_of_le hends]
    exact fun y hy => congrArg (· ^ 2) (hNormalize hy))
  rw [hEq] at hOutFlux
  exact ⟨hOutFlux.trans (by gcongr; linarith),
    hInFlux.trans (by gcongr; linarith)⟩

end CriticalCollapse.RrChainE
