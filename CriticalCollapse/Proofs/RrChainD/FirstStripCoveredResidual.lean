module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripResidualBulkFromData
public import CriticalCollapse.Proofs.Prio12.FirstStripActualWave
public import Mathlib.Topology.TietzeExtension

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set MeasureTheory NCData DoubleNull Elem EpsChainB

/-- RR-64-B1 (RR64B-CLOSE §§3.2–3.3). Both approximate residual
integrals on a covered curved past satisfy the source bulk powers
with the Region I data constant fixed before the cutoffs. -/
theorem rr64b1_coveredResidualEnergy_uniform
    (n c Λ A : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E₀ > 0, ∃ B > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀,
      let ce := cEps c eps
      let a := ce^2
      let b := 1-a
      let m := 1/(2*b)
      let α := alphaC ce
      let β := 2-α
      let K := (curveCoeffEps c Λ eps)^b
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      let t := uEps eps
      let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      let Full := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' D
      ∀ {E : Set (ℝ × ℝ)}, E ⊆ Full → UniqueDiffOn ℝ E →
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let Φ := phiA ce Λ θC φC ∘ w
      let ψ := fun q => φ (w q)-Φ q
      let f := partialU E ψ
      let g := partialV E ψ
      let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
      let κ := m*(4 : ℝ)^(-2*a)*|Λ| *(a+2)⁻¹
      let F := fun q : ℝ × ℝ =>
        2*partialU E (partialV E Φ) q-|q.1|⁻¹*partialV E Φ q+
          (|q.1|⁻¹*J q+κ*|q.1|^(a+1))*partialU E Φ q
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
      uIn < t → ContDiffOn ℝ 2 Φ Full → ContDiffOn ℝ 2 ψ E →
      ∀ p ∈ E, ∀ δ₁ δ₂ : ℝ,
      let Q := {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      Q ⊆ E →
      (∫ q in Q, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^δ₁ →
      (∀ W ∈ Icc (VC p.1) p.2, (∫ u in p.1..uC W, |u|^a*(f (u,W))^2) ≤ |p.1|^δ₂) →
      (∫ q in Q, |F q*g q| ∂(volume.prod volume)) ≤ B*|p.1|^(δ₁/2+1+(4*m-1)/(8*m^2)) ∧
      (∫ q in Q, |q.1|^a*|F q*f q| ∂(volume.prod volume)) ≤ B*|p.1|^(δ₂/2+a+2-α) := by
  obtain ⟨UB,hUB,EB,hEB,B,hB,HB⟩ := firstStrip_residualBulks_of_curveData n c Λ A hn hc hΛ hA
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow n hn
  have hn₀ : 0 < n := by linarith only [hn]
  refine ⟨UB,hUB,min EB EW,lt_min hEB hEW,2*n*B,by positivity,?_⟩
  intro eps he ce a b m α β K VC uC uIn huIn Ω r φ RI t D Full E hSub hDiff w θC φC Φ ψ f g J κ F
    hsolI hdata hIn hFull hψ p hp δ₁ δ₂ Q hQE hBoot₁ hBoot₂
  have heB : eps ∈ Ioo (0:ℝ) EB := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨he.1.le,he.2.le.trans (min_le_right _ _)⟩
  obtain ⟨ha,ha1,_,_,_⟩ := HW c hc eps heW
  have hce := sq_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) ha)
  have ht : t < 0 := uEps_neg he.1
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha1).2.1
  have hK : 0 < K := (firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha ha1).1
  let M := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
  have hEq : Full = M := firstStripPower_eq_realFirstStrip hΛ hce ha1 ht
  have hEM : E ⊆ M := hEq ▸ hSub
  have hpM := hEM hp
  have hΦ := hFull.mono hSub
  have hf : ContinuousOn f E := (contDiffOn_partialU (n := 1) hψ hDiff).continuousOn
  have hg : ContinuousOn g E := (contDiffOn_partialV (n := 1) hψ hDiff).continuousOn
  have hU (q : ℝ × ℝ) (hq : q ∈ E) : q.1 < 0 := (hEM hq).2.1.trans_lt ht
  have hV (q : ℝ × ℝ) (hq : q ∈ E) : q.2 < 0 :=
    (hEM hq).2.2.2.trans_lt (neg_neg_of_pos (mul_pos hK
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) β)))
  have hUpow (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) E :=
    continuousOn_fst.abs.rpow_const (fun q hq => Or.inl (abs_ne_zero.mpr (hU q hq).ne))
  have hJ : ContinuousOn J E :=
    (continuousOn_snd.abs.rpow_const (fun q hq => Or.inl (abs_ne_zero.mpr (hV q hq).ne))).const_mul _
  have hInv : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹) E :=
    continuousOn_fst.abs.inv₀ (fun q hq => abs_ne_zero.mpr (hU q hq).ne)
  have hΦV := contDiffOn_partialV (n := 1) hΦ hDiff
  have hΦU := contDiffOn_partialU (n := 1) hΦ hDiff
  have hF : ContinuousOn F E :=
    (((contDiffOn_partialU (n := 0) hΦV hDiff).continuousOn.const_mul _).sub
      (hInv.mul hΦV.continuousOn)).add
        (((hInv.mul hJ).add ((hUpow _).const_mul _)).mul hΦU.continuousOn)
  have hPastU {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G Q) :
      (∫ u in p.1..uC p.2, ∫ W in VC u..p.2, G (u,W)) = ∫ q in Q, G q ∂(volume.prod volume) :=
    (Prio12.strip2B_realFirstStripFubini ht hK hβ hpM hG).2.2.2.1
  have hPastV {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G Q) :
      (∫ W in VC p.1..p.2, ∫ u in p.1..uC W, G (u,W)) = ∫ q in Q, G q ∂(volume.prod volume) := by
    have H := Prio12.strip2B_realFirstStripFubini ht hK hβ hpM hG
    exact H.2.2.1.symm.trans H.2.2.2.1
  have hF₁ : ContinuousOn (fun q => |F q*g q|) Q := ((hF.mul hg).abs).mono hQE
  have hF₂ : ContinuousOn (fun q => |q.1|^a*|F q*f q|) Q :=
    ((hUpow a).mul ((hF.mul hf).abs)).mono hQE
  have hQc : IsCompact Q :=
    (Prio12.strip2B_realFirstStripFubini ht hK hβ hpM hF₁).2.2.2.2
  have extendGradient {g₀ : ℝ × ℝ → ℝ} (hg₀ : ContinuousOn g₀ Q) :
      ∃ g₁ : C(ℝ × ℝ,ℝ), EqOn g₁ g₀ Q := by
    let gQ : C(Q,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hg₀⟩
    obtain ⟨g₁,hG⟩ := ContinuousMap.exists_restrict_eq hQc.isClosed gQ
    exact ⟨g₁,fun q hq => congrArg (fun k : C(Q,ℝ) => k ⟨q,hq⟩) hG⟩
  obtain ⟨fExt,hfExt⟩ := extendGradient (hf.mono hQE)
  obtain ⟨gExt,hgExt⟩ := extendGradient (hg.mono hQE)
  have hQmem {W : ℝ} (hW : W ∈ Icc (VC p.1) p.2) {x : ℝ}
      (hx : x ∈ uIcc p.1 (uC W)) : (x,W) ∈ Q := by
    have hpW : (p.1,W) ∈ M := ⟨hpM.1,hpM.2.1,hW.1,hW.2.trans hpM.2.2.2⟩
    obtain ⟨s,⟨hs,hsV⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hpW
    have hs' : uC W = s := Prio12.strip2B_realFirstStripMatchingTime hK hβ
      (hs.2.trans_lt ht) hsV
    have hpNeg := hV p hp
    have hTime : uC W ≤ uC p.2 := by
      dsimp only [uC]
      apply neg_le_neg
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      apply div_le_div_of_nonneg_right _ hK.le
      rw [abs_of_neg hpNeg,abs_of_neg (hW.2.trans_lt hpNeg)]
      exact neg_le_neg hW.2
    rw [hs',uIcc_of_le hs.1] at hx
    have hrow := (realFirstStrip_horizontal ht hK hβ hpW hs hsV).2 x hx
    exact ⟨⟨hx.1,(hx.2.trans_eq hs'.symm).trans hTime⟩,hrow.2.2.1,hW.2⟩
  have hBoot₁' :
      (∫ x in p.1..uC p.2, ∫ W in VC x..p.2, |x|⁻¹*(gExt (x,W))^2) ≤ |p.1|^δ₁ := by
    have hIntegrand : ContinuousOn (fun q => |q.1|⁻¹*(gExt q)^2) Q :=
      (hInv.mul (gExt.continuous.continuousOn.pow 2)).mono hQE
    rw [hPastU hIntegrand]
    apply le_trans _ hBoot₁
    apply le_of_eq
    apply setIntegral_congr_fun hQc.measurableSet
    intro q hq
    dsimp only
    rw [hgExt hq]
  have hBoot₂' (W : ℝ) (hW : W ∈ Icc (VC p.1) p.2) :
      (∫ x in p.1..uC W, |x|^a*(fExt (x,W))^2) ≤ |p.1|^δ₂ := by
    apply le_trans _ (hBoot₂ W hW)
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [hfExt (hQmem hW hx)]
  let Ffull := fun q => 2*partialU Full (partialV Full Φ) q-|q.1|⁻¹*partialV Full Φ q+
    (|q.1|⁻¹*J q+κ*|q.1|^(a+1))*partialU Full Φ q
  have hFfull : EqOn F Ffull E := by
    have hVeq : EqOn (partialV E Φ) (partialV Full Φ) E := fun q hq =>
      Model2.partialV_subset hSub hDiff hq (hFull.differentiableOn (by norm_num) q (hSub hq))
    have hDV := (contDiffOn_partialV (n := 1) hFull
      (hEq.symm ▸ (realFirstStrip_calculus hIn
        ht hK hβ (by dsimp [β,α,alphaC]; nlinarith [sq_nonneg (a-3/4)])).2.2.1))
    intro q hq
    have hV₁ := (partialU_congr hVeq hq).trans
      (Model2.partialU_subset hSub hDiff hq (hDV.differentiableOn one_ne_zero q (hSub hq)))
    have hU₁ := Model2.partialU_subset hSub hDiff hq
      (hFull.differentiableOn (by norm_num) q (hSub hq))
    simp only [F,Ffull,hV₁,hVeq hq,hU₁]
  have hFfullC : ContinuousOn Ffull Q :=
    (hF.mono hQE).congr (fun q hq => (hFfull (hQE hq)).symm)
  have hBulk := HB eps heB uIn huIn Ω r φ hsolI hdata fExt gExt
    fExt.continuous.continuousOn gExt.continuous.continuousOn
    p.1 p.2 δ₁ δ₂ hpM hBoot₁' hBoot₂'
  change (∫ W in VC p.1..p.2, ∫ x in p.1..uC W,
    |(fun q => 2*partialU M (partialV M Φ) q-|q.1|⁻¹*partialV M Φ q+
      (|q.1|⁻¹*J q+κ*|q.1|^(a+1))*partialU M Φ q) (x,W)*gExt (x,W)|) ≤ _ ∧
    (∫ x in p.1..uC p.2, ∫ W in VC x..p.2, |x|^a*
      |(fun q => 2*partialU M (partialV M Φ) q-|q.1|⁻¹*partialV M Φ q+
        (|q.1|⁻¹*J q+κ*|q.1|^(a+1))*partialU M Φ q) (x,W)*fExt (x,W)|) ≤ _ at hBulk
  rw [← hEq] at hBulk
  change (∫ W in VC p.1..p.2, ∫ x in p.1..uC W, |Ffull (x,W)*gExt (x,W)|) ≤ _ ∧
    (∫ x in p.1..uC p.2, ∫ W in VC x..p.2, |x|^a*|Ffull (x,W)*fExt (x,W)|) ≤ _ at hBulk
  have hOut : ContinuousOn (fun q => |Ffull q*gExt q|) Q :=
    (hFfullC.mul gExt.continuous.continuousOn).abs
  have hIncoming : ContinuousOn (fun q => |q.1|^a*|Ffull q*fExt q|) Q :=
    ((hUpow a).mono hQE).mul ((hFfullC.mul fExt.continuous.continuousOn).abs)
  rw [hPastV hOut,hPastU hIncoming] at hBulk
  constructor
  · apply le_trans _ hBulk.1
    apply le_of_eq
    apply setIntegral_congr_fun hQc.measurableSet
    intro q hq
    dsimp only
    rw [hFfull (hQE hq),hgExt hq]
  · apply le_trans _ hBulk.2
    apply le_of_eq
    apply setIntegral_congr_fun hQc.measurableSet
    intro q hq
    dsimp only
    rw [hFfull (hQE hq),hfExt hq]

end CriticalCollapse.RrChainD
