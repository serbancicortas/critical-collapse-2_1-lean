module

public import CriticalCollapse.Proofs.RrChainD.GChartCoefficients
public import CriticalCollapse.Proofs.RrChainD.GIncomingTrace
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem GammaCe Rrx294 RrChainC DoubleNull

/-- STRIP2-CLOSE §4.1. The two-sided radius weight transports with the
inverse Jacobian. The comparison holds at the zero endpoint as well. -/
theorem strip2G_weightedJacobianTransfer {B C a m U X Y J R O : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hm : 0 ≤ m)
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : X ≤ B*Y) (hYX : Y ≤ B*X)
    (hJlo : B⁻¹ ≤ J) (hJhi : J ≤ B)
    (hRlo : C⁻¹*(U^(a+2)+X^m) ≤ R) (hRhi : R ≤ C*(U^(a+2)+X^m))
    (hOlo : C⁻¹*U^a ≤ O) (hOhi : O ≤ C*U^a) :
    let H := B*C*B^m
    H⁻¹*(U^(a+2)+Y^m) ≤ J*R ∧ J*R ≤ H*(U^(a+2)+Y^m) ∧
    H⁻¹*U^a ≤ J*O ∧ J*O ≤ H*U^a := by
  intro H
  have hB0 : 0 < B := one_pos.trans_le hB
  have hC0 : 0 < C := one_pos.trans_le hC
  have hBm : 1 ≤ B^m := Real.one_le_rpow hB hm
  have hBm0 : 0 < B^m := one_pos.trans_le hBm
  have hJ0 : 0 ≤ J := (inv_pos.mpr hB0).le.trans hJlo
  have hw (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ B*y) :
      U^(a+2)+x^m ≤ B^m*(U^(a+2)+y^m) := by
    have hp := Real.rpow_le_rpow hx hxy hm
    rw [Real.mul_rpow hB0.le hy] at hp
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (Real.rpow_nonneg hU _) hBm) hp
  have hlow : (B^m)⁻¹*(U^(a+2)+Y^m) ≤ U^(a+2)+X^m := by
    rw [inv_mul_le_iff₀ hBm0]
    exact hw Y X hY hX hYX
  have hRnonneg : 0 ≤ R := (by positivity : 0 ≤ C⁻¹*(U^(a+2)+X^m)).trans hRlo
  have hOnonneg : 0 ≤ O := (by positivity : 0 ≤ C⁻¹*U^a).trans hOlo
  have hInv : H⁻¹ ≤ (B*C)⁻¹ :=
    inv_anti₀ (mul_pos hB0 hC0) (le_mul_of_one_le_right (by positivity) hBm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      H⁻¹*(U^(a+2)+Y^m) = B⁻¹*(C⁻¹*((B^m)⁻¹*(U^(a+2)+Y^m))) := by
        dsimp [H]
        rw [mul_inv_rev, mul_inv_rev]
        ring
      _ ≤ B⁻¹*(C⁻¹*(U^(a+2)+X^m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow (by positivity)) (by positivity)
      _ ≤ J*R := mul_le_mul hJlo hRlo (by positivity) hJ0
  · calc
      J*R ≤ B*(C*(U^(a+2)+X^m)) := mul_le_mul hJhi hRhi hRnonneg hB0.le
      _ ≤ B*(C*(B^m*(U^(a+2)+Y^m))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hw X Y hX hY hXY) hC0.le) hB0.le
      _ = H*(U^(a+2)+Y^m) := by dsimp [H]; ring
  · calc
      H⁻¹*U^a ≤ (B*C)⁻¹*U^a :=
        mul_le_mul_of_nonneg_right hInv (Real.rpow_nonneg hU _)
      _ = B⁻¹*(C⁻¹*U^a) := by rw [mul_inv_rev]; ring
      _ ≤ J*O := mul_le_mul hJlo hOlo (by positivity) hJ0
  · calc
      J*O ≤ B*(C*U^a) := mul_le_mul hJhi hOhi hOnonneg hB0.le
      _ = (B*C)*U^a := by ring
      _ ≤ H*U^a := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hBm) (Real.rpow_nonneg hU _)

/-- STRIP2-CLOSE §§3.2 and 4.1. Apply the full landed coordinate theorem
to obtain both sides of the inverse Jacobian and both power-coordinate
comparisons on the actual strip. One coefficient works for every cone
and perturbation in the smallness range. -/
theorem strip2G_actualJacobianComparisons (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ B ≥ (1 : ℝ), ∀ c eps uIn V0 : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps < 1 → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      let w := tildeV eps (c^2) |uEps eps|
        (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x))
      ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
        B⁻¹ ≤ Real.exp (-coneLogJacobian E (c^2) V) ∧
        Real.exp (-coneLogJacobian E (c^2) V) ≤ B ∧
        |V| ≤ B*|w V| ∧ |w V| ≤ B*|V| := by
  obtain ⟨U,hU,A,hA,hComp⟩ := tildeVComparability n hn Λ hΛ
  let B := A*64
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hA0 : 0 < A := one_pos.trans_le hA
  have hAB : 4*A ≤ B := by dsimp [B]; linarith
  refine ⟨U,hU,B,hB,?_⟩
  intro c eps uIn V0 hc he he1 huIn hu hV0 D E S hSol hData hR hO w V hV
  have hVC := (RrChainA.rrP_actualVSeamUnit D E he).1
  obtain ⟨hLo,hHi,hVLo,hVHi⟩ :=
    hComp c eps uIn V0 hc he he1 huIn hu hV0 D E hSol hData hR hO V hV
  change A⁻¹*(4 : ℝ)^(-(c^2+2))*|V| ≤ |w V| at hVLo
  change |w V| ≤ 4*A*|V| at hVHi
  let L := A⁻¹*(4 : ℝ)^(-(c^2+2))
  have hL : 0 < L := by dsimp [L]; positivity
  have hLB : L⁻¹ ≤ B := by
    dsimp [L, B]
    rw [mul_inv_rev,Real.rpow_neg (by norm_num),inv_inv,inv_inv,mul_comm]
    have h4 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (show c^2+2 ≤ (3 : ℝ) by linarith [(Phia285.canonicalParameter_bounds hn hc).2.1])
    norm_num at h4
    exact mul_le_mul_of_nonneg_left h4 hA0.le
  have hDeriv : derivWithin w (Icc (epsilonVSeam n c Λ eps) 0) V =
      Real.exp (coneLogJacobian E (c^2) V) := by
    have hEq := strip2G_actualChart_eq_integral (a := c^2) E hV0
    change derivWithin _ _ _ = _
    rw [derivWithin_congr hEq (hEq hV)]
    exact (RrChainB.rrF1ChDef_hasDerivWithinAt
      ((strip2G_actualLogJacobianC3 (a := c^2) E).continuousOn.mono
        (Icc_subset_Icc le_rfl hV0)) hV).derivWithin (uniqueDiffOn_Icc hVC _ hV)
  change L ≤ derivWithin w _ V at hLo
  change derivWithin w _ V ≤ 4*A at hHi
  rw [Real.exp_neg, ← hDeriv]
  refine ⟨inv_anti₀ (hL.trans_le hLo) (hHi.trans hAB),
    (inv_anti₀ hL hLo).trans hLB, ?_,
    hVHi.trans (mul_le_mul_of_nonneg_right hAB (abs_nonneg _))⟩
  calc
    |V| = L⁻¹*(L*|V|) := by rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
    _ ≤ L⁻¹*|w V| := mul_le_mul_of_nonneg_left hVLo (by positivity)
    _ ≤ B*|w V| := mul_le_mul_of_nonneg_right hLB (abs_nonneg _)

/-- STRIP2-CLOSE §§2.3 and 4.1. Convert the radius and lapse coefficient
bounds in the original closed strip into the coefficient rows for the
actual renormalized solution. The zeroth-order radius error gives a
positive comparison after shrinking the cone by a fixed amount. -/
theorem strip2G_actualBulkRows {uIn uEnd eps Λ vC VC V0 a m B C : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < uEnd) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hcover : strip2 uIn uEnd VC ⊆ E.domainEps)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hsmall : |uIn| ≤ (4*C)⁻¹) :
    let w := tildeV eps a |uEnd|
      (fun x => E.OmegaSq (uEnd,x)/partialV E.domain E.radius (uEnd,x))
    let fi := Function.invFunOn w (Icc VC 0)
    let Dw := strip2 uIn uEnd (w VC)
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a (fi p.2))
    let H := 4*(B*C*B^m)
    (∀ V ∈ Icc VC 0,
      B⁻¹ ≤ Real.exp (-coneLogJacobian E a V) ∧
      Real.exp (-coneLogJacobian E a V) ≤ B ∧
      |V| ≤ B*|w V| ∧ |w V| ≤ B*|V|) →
    (∀ p ∈ strip2 uIn uEnd VC,
      C⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤ partialV E.domainEps E.radiusEps p ∧
      partialV E.domainEps E.radiusEps p ≤ C*(|p.1|^(a+2)+|p.2|^m) ∧
      C⁻¹*|p.1|^a ≤ E.OmegaEpsSq p ∧ E.OmegaEpsSq p ≤ C*|p.1|^a ∧
      |E.radiusEps p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
      |partialU E.domainEps E.radiusEps p+1/2| ≤ C*|p.1|^(a+1)) →
    1 ≤ H ∧ ∀ p ∈ Dw,
      |p.1| ≤ H*rw p ∧ rw p ≤ H*|p.1| ∧ |partialU Dw rw p| ≤ H ∧
      H⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤ partialV Dw rw p ∧
      partialV Dw rw p ≤ H*(|p.1|^(a+2)+|p.2|^m) ∧
      H⁻¹*|p.1|^a ≤ Ωw p ∧ Ωw p ≤ H*|p.1|^a := by
  intro w fi Dw rw Ωw H hcomp hrows
  let L := B*C*B^m
  have hC0 := one_pos.trans_le hC
  have hBC : C ≤ B*C := le_mul_of_one_le_left hC0.le hB
  have hCL : C ≤ L := hBC.trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hB hm))
  have hL0 := hC0.trans_le hCL
  have hLH : L ≤ H := le_mul_of_one_le_left hL0.le (by norm_num)
  have h4H : 4 ≤ H := by
    change 4 ≤ 4*L
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hC.trans hCL) (by norm_num : (0:ℝ) ≤ 4)
  have h2H : C+1/2 ≤ H := by
    change C+1/2 ≤ 4*L
    linarith only [hCL,hC]
  have hd := strip2G_actualChartC4 (a := a) E hVC hV0
  have hcv := strip2G_actualChartCoefficients (a := a) E hu hVC hV0 hcover
  have hcu := (strip2G_actualChartTangential (a := a) E hu hVC hV0 hcover).1
  refine ⟨by linarith only [h4H],?_⟩
  intro p hp
  let q := (p.1,fi p.2)
  have hq : q ∈ strip2 uIn uEnd VC := ⟨hp.1,hp.2.1,hd.mapsTo_inv hp.2.2⟩
  have hqEq : (q.1,w q.2) = p := Prod.ext rfl (hd.rightInvOn hp.2.2)
  obtain ⟨hVlo,hVhi,hOlo,hOhi,hR,hRu⟩ := hrows q hq
  obtain ⟨hJlo,hJhi,hX,hY⟩ := hcomp q.2 hq.2.2
  have hwp : w q.2 = p.2 := congrArg Prod.snd hqEq
  rw [hwp] at hX hY
  obtain ⟨hVeq,hOeq,_⟩ := hcv q hq
  change partialV Dw rw (q.1,w q.2) = _ at hVeq
  change Ωw (q.1,w q.2) = _ at hOeq
  rw [hqEq] at hVeq hOeq
  obtain ⟨hRvLo,hRvHi,hΩlo,hΩhi⟩ :=
    strip2G_weightedJacobianTransfer hB hC hm (abs_nonneg q.1)
      (abs_nonneg q.2) (abs_nonneg p.2) hX hY hJlo hJhi hVlo hVhi hOlo hOhi
  change |rw p-|p.1|/2| ≤ C*|p.1|^(a+2) at hR
  change |partialU E.domainEps E.radiusEps q+1/2| ≤ C*|p.1|^(a+1) at hRu
  have hp1 : p.1 < 0 := hp.2.1.trans_lt D.ha
  have hIn : uIn < 0 := hu.trans D.ha
  have hUsmall : |p.1| ≤ (4*C)⁻¹ := by
    rw [abs_of_neg hp1]
    rw [abs_of_neg hIn] at hsmall
    exact (neg_le_neg hp.1).trans hsmall
  have hU1 : |p.1| ≤ 1 := hUsmall.trans
    (inv_le_one_of_one_le₀ (by linarith only [hC]))
  have hCU : C*|p.1| ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_left hUsmall (show 0 ≤ 4*C by positivity)
    rw [mul_inv_cancel₀ (by positivity : 4*C ≠ 0)] at hh
    linarith only [hh]
  have hRadErr : |rw p-|p.1|/2| ≤ |p.1|/4 := by
    calc
      _ ≤ C*|p.1|^(a+2) := hR
      _ ≤ C*|p.1|^(2 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hp1.ne) hU1 (by linarith)) hC0.le
      _ = (C*|p.1|)*|p.1| := by rw [Real.rpow_two]; ring
      _ ≤ (1/4)*|p.1| := mul_le_mul_of_nonneg_right hCU (abs_nonneg _)
      _ = |p.1|/4 := by ring
  have hRad := abs_le.mp hRadErr
  have hr0 : 0 ≤ rw p := by linarith only [hRad.1, abs_nonneg p.1]
  have hRu1 : |partialU Dw rw p+1/2| ≤ C := by
    have hEq : partialU Dw rw p = partialU E.domainEps E.radiusEps q := hcu p hp
    rw [hEq]
    exact hRu.trans (mul_le_of_le_one_right hC0.le
      (Real.rpow_le_one (abs_nonneg _) hU1 (by linarith)))
  have hRuAbs : |partialU Dw rw p| ≤ C+1/2 := by
    have hh := abs_sub (partialU Dw rw p+1/2) (1/2 : ℝ)
    simp only [add_sub_cancel_right] at hh
    exact hh.trans (add_le_add hRu1 (by norm_num))
  have hi := inv_anti₀ hL0 hLH
  refine ⟨?_, ?_, hRuAbs.trans h2H, ?_, ?_, ?_, ?_⟩
  · exact (show |p.1| ≤ 4*rw p by linarith only [hRad.1]).trans
      (mul_le_mul_of_nonneg_right h4H hr0)
  · exact (show rw p ≤ 4*|p.1| by linarith only [hRad.2,abs_nonneg p.1]).trans
      (mul_le_mul_of_nonneg_right h4H (abs_nonneg _))
  · rw [hVeq]
    exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans hRvLo
  · rw [hVeq]
    exact hRvHi.trans (mul_le_mul_of_nonneg_right hLH (by positivity))
  · rw [hOeq]
    exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans hΩlo
  · rw [hOeq]
    exact hΩhi.trans (mul_le_mul_of_nonneg_right hLH (by positivity))

end CriticalCollapse.RrChainD
