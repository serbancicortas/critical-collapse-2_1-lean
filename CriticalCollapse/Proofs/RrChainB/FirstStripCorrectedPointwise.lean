module

public import CriticalCollapse.Proofs.RrChainB.FirstStripCorrectedMetric
public import CriticalCollapse.Proofs.RrChainB.FirstStripPointwiseChart
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedPartials

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set DoubleNull RrChainD

/-- RR-64-B1 (B1-C0, B1-φ, B1-Ωu, B1-ΩV and B1-uu), RR-64-B
§3.5. The actual closed corrected chart has the metric, scalar and
lapse weights inherited from the power chart. The outgoing lapse is
the clean derivative and the raw identity retains the signed anomaly. -/
theorem rr64B1_correctedPointwise {E : Set (ℝ × ℝ)} {Λ s t a m N lo hi B : ℝ}
    {H : ℝ → ℝ} {Ω R φ : ℝ × ℝ → ℝ}
    (hst : s < t) (ht : t < 0) (hH : ContDiffOn ℝ 1 H (Icc s t))
    (hSmall : ∀ V ∈ Icc s t, |H V| ≤ Real.log 2)
    (hJ : MapsTo Prod.snd E (Icc s t)) (hSol : IsDoubleNullSolution 3 Λ E Ω R φ)
    (hm : 1 ≤ m) (hmN : m ≤ N) (hlo : 0 < lo) (hhi : 0 < hi) (hB : 0 ≤ B) :
    let χ := renormalizedV H t
    let F := fun q : ℝ × ℝ => (q.1,χ q.2)
    let Ehat := F '' E
    let inv := Function.invFunOn χ (Icc s t)
    let w := fun q : ℝ × ℝ => (q.1,inv q.2)
    let Ωhat := fun q => Ω (w q)*Real.exp (-H (inv q.2))
    let Rhat := R ∘ w
    let φhat := φ ∘ w
    let ℓ := fun q => Real.log (Ω q)
    let ℓhat := fun q => Real.log (Ωhat q)
    let clean := fun q : ℝ × ℝ => partialV E ℓ q - derivWithin H (Icc s t) q.2
    ∀ q qc : ℝ × ℝ, qc ∈ E → q ∈ E → qc.2 = q.2 → q.1 < 0 → qc.1 < 0 →
      let U := |q.1|
      let Uc := |qc.1|
      let V := |q.2|
      let W := (V^(2*m-1)*U^(-a)+U^(2:ℝ))⁻¹
      let Y := U^(a+2)+V^(2*m-1)
      (lo*W ≤ Ω q/partialV E R q ∧ Ω q/partialV E R q ≤ hi*W) →
      (lo*Y ≤ partialV E R q ∧ partialV E R q ≤ hi*Y) →
      (lo*U^a ≤ Ω q ∧ Ω q ≤ hi*U^a) →
      |partialV E φ q| ≤ B*(V^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) →
      |partialU E (partialV E φ) q| ≤ B*(V^(m-1)*U^(-(3/2):ℝ)+U^a) →
      |clean q|+|clean qc| ≤ B*(U^(a+1)+V^(m-1)*Uc^(-(1/2):ℝ)) →
      let Vhat := |(F q).2|
      let Wcorr := (Vhat^(2*m-1)*U^(-a)+U^(2:ℝ))⁻¹
      let Ycorr := U^(a+2)+Vhat^(2*m-1)
      let lo' := lo/(2*(2:ℝ)^(2*N))
      let hi' := 2*(2:ℝ)^(2*N)*hi
      let B' := 2*B*(2:ℝ)^N
      (lo'*Wcorr ≤ Ωhat (F q)/partialV Ehat Rhat (F q) ∧
        Ωhat (F q)/partialV Ehat Rhat (F q) ≤ hi'*Wcorr) ∧
      (lo'*Ycorr ≤ partialV Ehat Rhat (F q) ∧ partialV Ehat Rhat (F q) ≤ hi'*Ycorr) ∧
      (lo'*U^a ≤ Ωhat (F q) ∧ Ωhat (F q) ≤ hi'*U^a) ∧
      Rhat (F q) = R q ∧ partialU Ehat Rhat (F q) = partialU E R q ∧
      partialU Ehat (partialU Ehat Rhat) (F q) = partialU E (partialU E R) q ∧
      partialU Ehat φhat (F q) = partialU E φ q ∧
      partialU Ehat ℓhat (F q) = partialU E ℓ q ∧
      |partialV Ehat φhat (F q)| ≤ B'*(Vhat^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) ∧
      |partialU Ehat (partialV Ehat φhat) (F q)| ≤ B'*(Vhat^(m-1)*U^(-(3/2):ℝ)+U^a) ∧
      |partialV Ehat ℓhat (F q)|+|partialV Ehat ℓhat (F qc)| ≤
        B'*(U^(a+1)+Vhat^(m-1)*Uc^(-(1/2):ℝ)) ∧
      partialV E ℓ q = Real.exp (H q.2)*partialV Ehat ℓhat (F q) + derivWithin H (Icc s t) q.2 := by
  intro χ F Ehat inv w Ωhat Rhat φhat ℓ ℓhat clean q qc hc hq hv hu huc U Uc V W Y
    hγ hR hΩ hφ hMix hL Vhat Wcorr Ycorr lo' hi' B'
  obtain ⟨_,_,hBack,hPart⟩ := rr64b1_correctedPartials hst hH hSol.2.1 hJ
  have hR₁ : ContDiffOn ℝ 1 R E := hSol.2.2.2.1.of_le (by norm_num)
  have hR₂ : ContDiffOn ℝ 2 R E := hSol.2.2.2.1.of_le (by norm_num)
  have hφ₁ : ContDiffOn ℝ 1 φ E := hSol.2.2.2.2.1.of_le (by norm_num)
  have hφ₂ : ContDiffOn ℝ 2 φ E := hSol.2.2.2.2.1.of_le (by norm_num)
  have hΩ₁ : ContDiffOn ℝ 1 Ω E := hSol.2.2.1.of_le (by norm_num)
  have hLP := rr64b1_correctedLapsePartials hst hH hSol.2.1 hJ hΩ₁ hSol.2.2.2.2.2.1
  obtain ⟨hLV,hLU,hLVjet⟩ := hLP q hq
  have hLCjet := (hLP qc hc).2.2
  obtain ⟨hRU,hRV⟩ := (hPart R hR₁).1 q hq
  have hRUU := ((hPart R hR₁).2 hR₂ q hq).1
  obtain ⟨hφU,hφV⟩ := (hPart φ hφ₁).1 q hq
  have hφUV := ((hPart φ hφ₁).2 hφ₂ q hq).2
  change Ωhat (F q) = Ω q*Real.exp (-H q.2) at hLV
  change partialU Ehat ℓhat (F q) = partialU E ℓ q at hLU
  change partialV Ehat ℓhat (F q) = Real.exp (-H q.2)*clean q at hLVjet
  change partialV Ehat ℓhat (F qc) = Real.exp (-H qc.2)*clean qc at hLCjet
  change partialU Ehat Rhat (F q) = partialU E R q at hRU
  change partialV Ehat Rhat (F q) = Real.exp (-H q.2)*partialV E R q at hRV
  change partialU Ehat (partialU Ehat Rhat) (F q) = partialU E (partialU E R) q at hRUU
  change partialU Ehat φhat (F q) = partialU E φ q at hφU
  change partialV Ehat φhat (F q) = Real.exp (-H q.2)*partialV E φ q at hφV
  change partialU Ehat (partialV Ehat φhat) (F q) =
    Real.exp (-H q.2)*partialU E (partialV E φ) q at hφUV
  have hMetric := rr64B1_correctedMetric (N := N) (hJ hq) ht.le hH.continuousOn hSmall
    (abs_pos.mpr hu.ne) (by linarith : 0 ≤ 2*m-1) hmN hlo hhi hγ hR hΩ
  have hJets := rr64B1_pointwiseChartTransfer ht (hJ hq) hH.continuousOn hSmall hm hmN
    (abs_pos.mpr hu.ne) (abs_pos.mpr huc.ne) hB hφ hMix hL
  have hh : w (F q) = q := hBack q hq
  refine ⟨?_,?_,?_,congrArg R hh,hRU,hRUU,hφU,hLU,?_,?_,?_,?_⟩
  · rw [hLV,hRV,mul_comm (Ω q)]
    exact hMetric.1
  · rw [hRV]
    exact hMetric.2.1
  · rw [hLV,mul_comm (Ω q)]
    exact hMetric.2.2
  · rw [hφV]
    exact hJets.1
  · rw [hφUV]
    exact hJets.2.1
  · rw [hLVjet,hLCjet,hv]
    exact hJets.2.2
  · rw [hLVjet,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    dsimp only [clean]
    ring

end CriticalCollapse.RrChainB
