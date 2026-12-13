module

public import CriticalCollapse.Proofs.RrChainC.StripA3PastScalar
public import CriticalCollapse.Proofs.RrChainC.StripScalarPastData

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e1)–(e3)): the actual
within-strip scalar product in the mixed-lapse equation satisfies all
four corrected bounds. Error regularity and the decomposition into
actual and approximate derivatives follow from the source solution;
the outgoing approximate bound is derived from its actual cone datum.
This analytic implication still requires the source energy/bootstrap
and first-order data bounds and does not assert strip existence. -/
theorem strip2B_actualA3PastScalarProduct {T U W V Λ a q rho K C0 C2 M1 M2 d1 d2 : ℝ}
    (hV : V ∈ Ioc (-W) 0) (hT : 0 < T) (hTU : T < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (ha : 0 < a) (ha1 : a ≤ 1) (hq : 0 ≤ q) (hrho : 0 < rho)
    (hK : 0 ≤ K) (hC0 : 0 ≤ C0) (hC2 : 0 ≤ C2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hbalance : rho*(q+1) = (a+2)/2) (hwidth : W ≤ K*T^rho)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc (-U) (-T) ×ˢ Icc (-W) V) Ω r φ)
    (hA : ∀ t ∈ Icc (-W) V,
      (∫ s in -U..-T, |s|^a*(partialU (Icc (-U) (-T) ×ˢ Icc (-W) V)
        (stripPsi (-T) (-W) φ) (s,t))^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*
      (partialV (Icc (-U) (-T) ×ˢ Icc (-W) V) (stripPsi (-T) (-W) φ) (s,t))^2) ≤ M1*U^d1)
    (hN : ∀ s ∈ Icc (-U) (-T),
      |partialU (Icc (-U) (-T) ×ˢ Icc (-W) V) φ (s,-W)| ≤ C0*|s|^(-1 : ℝ))
    (hdata : ∀ v ∈ Icc (-W) V,
      |partialV (Icc (-U) (-T) ×ˢ Icc (-W) V) φ (-T,v)| ≤
        C2*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) :
    (∫ s in -U..-T, ∫ t in -W..V,
      |partialU (Icc (-U) (-T) ×ˢ Icc (-W) V) φ (s,t)*
        partialV (Icc (-U) (-T) ×ˢ Icc (-W) V) φ (s,t)|) ≤
      Real.sqrt (K*M1*M2)*U^((d1+d2+rho+1-a)/2) +
      Real.sqrt ((2*C2^2)*M2/a*(K^2+K^(2*q+2)))*U^(d2/2+1) +
      Real.sqrt ((C0+C2*(K+K^(q+1))/2)^2*(2*K/rho)*M1)*U^(d1/2+rho/4) +
      2*(C0+C2*(K+K^(q+1))/2)*C2*(K+K^(q+1))*U^((a+1)/2) := by
  have hTUlt : T < U := hTU
  let D := Icc (-U) (-T) ×ˢ Icc (-W) V
  let φa := stripPhiA (-T) (-W) φ
  let ψ := stripPsi (-T) (-W) φ
  have hφ : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1
  let C1 := C0+C2*(K+K^(q+1))/2
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have happrox := strip2B_approximateScalarPastBounds ⟨hV.1.le,hV.2⟩ hV.1 hT hTUlt
    (hTUlt.le.trans hU1) hW ha.le hq hrho.le hK hC2 hbalance hwidth hφ hN hdata
  have hregA := (strip2B_approximateScalarPast (neg_lt_neg hTUlt) (neg_neg_of_pos hT) hV.1 hφ).1
  have hreg : ContDiffOn ℝ 2 φa D ∧ ContDiffOn ℝ 2 ψ D := ⟨hregA,hφ.sub hregA⟩
  have hψU : ContinuousOn (partialU D ψ) D :=
    (contDiffOn_partialU (n := 1) hreg.2 hsol.2.1).continuousOn
  have hψV : ContinuousOn (partialV D ψ) D :=
    (contDiffOn_partialV (n := 1) hreg.2 hsol.2.1).continuousOn
  have haU : ContinuousOn (partialU D φa) D :=
    (contDiffOn_partialU (n := 1) hreg.1 hsol.2.1).continuousOn
  have haV : ContinuousOn (partialV D φa) D :=
    (contDiffOn_partialV (n := 1) hreg.1 hsol.2.1).continuousOn
  have hchart : D = Icc (-U) (-T) ×ˢ Icc (-W) V := rfl
  have hprod := strip2B_A3PastScalarProduct ⟨hV.1.le,hV.2⟩ hT hTUlt.le hU1 hW ha ha1 hq hrho
    hK hC1 hC2 hM1 hM2 hbalance hwidth
    (hψU.mono (by rw [← hchart])) (hψV.mono (by rw [← hchart]))
    (haU.mono (by rw [← hchart])) (haV.mono (by rw [← hchart])) hA hD
    (fun p hp => (happrox p hp).1)
    (fun p hp => (happrox p hp).2)
  have heq : (∫ s in -U..-T, ∫ t in -W..V,
      |partialU D φ (s,t)*partialV D φ (s,t)|) =
      ∫ s in -U..-T, ∫ t in -W..V,
        |(partialU D ψ (s,t)+partialU D φa (s,t))*
          (partialV D ψ (s,t)+partialV D φa (s,t))| := by
    apply intervalIntegral.integral_congr
    intro s hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (neg_le_neg hTUlt.le)] at hs
    rw [uIcc_of_le hV.1.le] at ht
    have hp : (s,t) ∈ D := ⟨hs,ht⟩
    have hdu := partialU_sub (hsol.2.1 _ hp)
      ((hφ _ hp).differentiableWithinAt (by norm_num))
      ((hreg.1 _ hp).differentiableWithinAt (by norm_num))
    have hdv := partialV_sub (hsol.2.1 _ hp)
      ((hφ _ hp).differentiableWithinAt (by norm_num))
      ((hreg.1 _ hp).differentiableWithinAt (by norm_num))
    change partialU D ψ (s,t) = partialU D φ (s,t)-partialU D φa (s,t) at hdu
    change partialV D ψ (s,t) = partialV D φ (s,t)-partialV D φa (s,t) at hdv
    dsimp only
    rw [hdu,hdv,sub_add_cancel,sub_add_cancel]
  rw [heq]
  exact hprod

end CriticalCollapse.RrChainC
