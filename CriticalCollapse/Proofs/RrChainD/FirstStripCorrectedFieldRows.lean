module

public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedPartials
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedWeights

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set DoubleNull

/-- RR-64-B §3.5 (B1-C0 and B1-phi). The model weights on the actual
corrected image follow from the corresponding raw pointwise rows.
The same pullback proves invariance of Gamma and keeps the incoming
scalar, radius and radius-slope estimates on the closed strip. -/
theorem rr64b1_correctedFieldRows {a b n m α d δ B L lo hi gl gh : ℝ}
    {H : ℝ → ℝ} {P : Set (ℝ × ℝ)} {O R Φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hP : UniqueDiffOn ℝ P) (hJ : MapsTo Prod.snd P (Icc a b))
    (hO : ContDiffOn ℝ 1 O P) (hOp : ∀ q ∈ P, 0 < O q)
    (hR : ContDiffOn ℝ 2 R P) (hΦ : ContDiffOn ℝ 2 Φ P)
    (hm : 1 ≤ m) (hmn : m ≤ n) (hB : 0 ≤ B)
    (hlo : 0 < lo) (hhi : 0 < hi) (hgl : 0 < gl) (hgh : 0 < gh)
    (hU : ∀ q ∈ P, q.1 < 0)
    (hChart : ∀ V ∈ Icc a b, (1/2 : ℝ) ≤ Real.exp (-H V) ∧ Real.exp (-H V) ≤ 2 ∧
      (1/2 : ℝ)*|V| ≤ |RrChainB.renormalizedV H b V| ∧
      |RrChainB.renormalizedV H b V| ≤ 2*|V|)
    (hRaw : ∀ q ∈ P,
      let U := |q.1|
      let W := U^(α+2)+|q.2|^(2*m-1)
      let G := (U^2+|q.2|^(2*m-1)*U^(-α))⁻¹
      |R q-U/2| ≤ L*U^(α+2) ∧
      |partialU P R q+1/2| ≤ L*U^2 ∧
      lo*W ≤ partialV P R q ∧ partialV P R q ≤ hi*W ∧
      lo*U^α ≤ O q ∧ O q ≤ hi*U^α ∧
      gl*G ≤ O q/partialV P R q ∧ O q/partialV P R q ≤ gh*G ∧
      |partialU P Φ q-d/U| ≤ B*U^δ ∧
      |partialV P Φ q| ≤ B*(|q.2|^(m-1)*U^(-(1/2):ℝ)+U^(α+1)) ∧
      |partialU P (partialV P Φ) q| ≤ B*(|q.2|^(m-1)*U^(-(3/2):ℝ)+U^α)) :
    let J := Icc a b
    let g := RrChainB.renormalizedV H b
    let gi := Function.invFunOn g J
    let F := fun q : ℝ × ℝ => (q.1,g q.2)
    let E := F '' P
    let w := fun q : ℝ × ℝ => (q.1,gi q.2)
    let O' := fun q => O (w q)*Real.exp (-H (gi q.2))
    let R' := R ∘ w
    let Φ' := Φ ∘ w
    let K := (2:ℝ)^(2*n)
    ∀ q ∈ P,
      let U := |q.1|
      let W := U^(α+2)+|g q.2|^(2*m-1)
      let G := (U^2+|g q.2|^(2*m-1)*U^(-α))⁻¹
      |R' (F q)-U/2| ≤ L*U^(α+2) ∧
      |partialU E R' (F q)+1/2| ≤ L*U^2 ∧
      (lo/(2*K))*W ≤ partialV E R' (F q) ∧ partialV E R' (F q) ≤ (2*K*hi)*W ∧
      (lo/2)*U^α ≤ O' (F q) ∧ O' (F q) ≤ (2*hi)*U^α ∧
      (gl/K)*G ≤ O' (F q)/partialV E R' (F q) ∧ O' (F q)/partialV E R' (F q) ≤ (K*gh)*G ∧
      |partialU E Φ' (F q)-d/U| ≤ B*U^δ ∧
      |partialV E Φ' (F q)| ≤ (2*K*B)*(|g q.2|^(m-1)*U^(-(1/2):ℝ)+U^(α+1)) ∧
      |partialU E (partialV E Φ') (F q)| ≤
        (2*K*B)*(|g q.2|^(m-1)*U^(-(3/2):ℝ)+U^α) := by
  intro J g gi F E w O' R' Φ' K q hq U W G
  obtain ⟨_,_,hw,HFields⟩ := rr64b1_correctedPartials hab hH hP hJ
  obtain ⟨hRu,hRv⟩ := (HFields R (hR.of_le (by norm_num))).1 q hq
  obtain ⟨hΦu,hΦv⟩ := (HFields Φ (hΦ.of_le (by norm_num))).1 q hq
  have hΦuv := ((HFields Φ (hΦ.of_le (by norm_num))).2 hΦ q hq).2
  have hLapse := (rr64b1_correctedLapsePartials hab hH hP hJ hO hOp q hq).1
  change O' (F q) = O q*Real.exp (-H q.2) at hLapse
  change partialV E R' (F q) = _ at hRv
  have hGamma : O' (F q)/partialV E R' (F q) = O q/partialV P R q := by
    rw [hLapse,hRv]
    exact (RrChainB.rrF1ChDef_lapse (hOp q hq) (H := H q.2) (P := partialV P R q)).2
  obtain ⟨hr,hu,hrl,hrh,hol,hoh,hgl',hgh',hpu,hpv,hpuv⟩ := hRaw q hq
  obtain ⟨hjl,hjh,hWl,hWh⟩ := hChart q.2 (hJ hq)
  have hpos : 0 < U := abs_pos.mpr (hU q hq).ne
  obtain ⟨hRl,hRh,hOl,hOh,hGl,hGh⟩ := rr64b1_correctedGeometryWeights hm hmn hpos
    hWl hWh hjl hjh hlo hhi hgl hgh hrl hrh hol hoh hgl' hgh'
  have hφv := rr64b1_correctedJetWeight hm hmn hWl hWh (Real.exp_pos _).le hjh
    hB (by positivity : 0 ≤ U^(-(1/2):ℝ)) (by positivity : 0 ≤ U^(α+1)) hpv
  have hφuv := rr64b1_correctedJetWeight hm hmn hWl hWh (Real.exp_pos _).le hjh
    hB (by positivity : 0 ≤ U^(-(3/2):ℝ)) (by positivity : 0 ≤ U^α) hpuv
  have hValue : R' (F q) = R q := congrArg R (hw q hq)
  change partialU E R' (F q) = _ at hRu
  change partialU E Φ' (F q) = _ at hΦu
  change partialV E Φ' (F q) = _ at hΦv
  change partialU E (partialV E Φ') (F q) = _ at hΦuv
  rw [hValue,hRu,hGamma,hRv,hLapse,hΦu,hΦv,hΦuv,mul_comm (O q)]
  exact ⟨hr,hu,hRl,hRh,hOl,hOh,hGl,hGh,hpu,hφv,hφuv⟩

end CriticalCollapse.RrChainD
