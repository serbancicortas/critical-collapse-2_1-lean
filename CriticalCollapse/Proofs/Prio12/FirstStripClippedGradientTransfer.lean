module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripApproximationTransfer
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian

@[expose] public section

namespace CriticalCollapse.Prio12

open Set NCData EpsChainB DoubleNull Elem

/-- RR64B-CLOSE §§3.1–3.2. Bounds on a smooth representative of the
clipped approximation give both approximate-gradient bounds on the
covered power chart, with the original traces and derivative domain. -/
theorem rr64b1_clippedGradientTransfer {c Λ eps uIn n P : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hn : 4 ≤ n) (hP : 0 ≤ P)
    (ha : 3/4 ≤ (cEps c eps)^2) (ha1 : (cEps c eps)^2 < 1)
    (hmn : 1/(2*(1-(cEps c eps)^2)) ≤ n)
    {θ φC θE φE : ℝ → ℝ} {T : Set (ℝ × ℝ)} :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let R := regionII d Λ uIn
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let E := F '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let G := phiA d Λ θE φE
    let Φ := phiA d Λ θ φC ∘ w
    UniqueDiffOn ℝ E → T ⊆ E → UniqueDiffOn ℝ T →
    EqOn θE θ (Icc (vCurve d Λ uIn) (vCurve d Λ t)) →
    EqOn φE φC (Icc uIn t) →
    ContDiffOn ℝ 2 G R →
    (∀ p ∈ R, |partialV R G p| ≤ P*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ)) ∧
      |partialU R G p| ≤ P*|p.1|⁻¹) →
    ContDiffOn ℝ 2 Φ T ∧
      ∀ q ∈ T, |partialU T Φ q| ≤ (2*n*P)*|q.1|⁻¹ ∧
        |partialV T Φ q| ≤ (2*n*P)*(|q.1|^(-(1/2):ℝ))*|q.2|^(m-1) := by
  intro t d b m R S F E w G Φ hE hTE hT hθ hφ hG hBounds
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb : 0 < b := sub_pos.mpr ha1
  have ht := uEps_neg he
  have hm : 0 < m := one_div_pos.mpr (mul_pos (by norm_num) hb)
  have hNeg (q : ℝ × ℝ) (hq : q ∈ S) : q.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he hd q hq
  have hSR : S ⊆ R := fun q hq => Eps290.regionIIEps_mem_regionII ht hq.1 (hNeg q hq)
  have hwF (q : ℝ × ℝ) (hq : q ∈ S) : w (F q) = q := by
    simp only [F,w,negativePowerChart_inverse hb.ne' (hNeg q hq),Prod.eta]
  have hwS : w '' E = S := by
    change w '' (F '' S) = S
    rw [image_image]
    ext q
    exact ⟨fun ⟨p,hp,heq⟩ => (hwF p hp).symm.trans heq ▸ hp,
      fun hq => ⟨q,hq,hwF q hq⟩⟩
  have hEneg : MapsTo Prod.snd E (Iio (0:ℝ)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact (negativePowerChart_diffeomorphism hb 1).mapsTo (hNeg p hp)
  have hw : ContDiffOn ℝ 2 w E := contDiffOn_fst.prodMk
    ((negativePowerChart_contDiffOn b⁻¹ 2).comp contDiffOn_snd hEneg)
  have hS : UniqueDiffOn ℝ S := by
    rw [← hwS]
    exact (negativePowerChart_nullReparam (inv_pos.mpr hb) (fun _ hq => hEneg hq) 2).uniqueDiffOn_image
      (by norm_num) hE
  have hwMaps : MapsTo w E R := by
    rintro _ ⟨p,hp,rfl⟩
    rw [hwF p hp]
    exact hSR hp
  have hReg : ContDiffOn ℝ 2 (G ∘ w) E := hG.comp hw hwMaps
  obtain ⟨hEq,hUeq,hVeq,_⟩ :=
    firstStrip_approximationTransfer hΛ he hd ha1 hθ.symm hφ.symm hReg hE hTE hT
  refine ⟨(hReg.mono hTE).congr (hEq.mono hTE),?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := hTE hq
  have hv := hNeg p hp
  have hv0 := abs_pos.mpr hv.ne
  have hDiff := hG.differentiableOn (by norm_num) p (hSR hp)
  obtain ⟨hU,hV⟩ := negativePowerChart_partials hb hNeg hS hp (hDiff.mono hSR)
  change partialU E (G ∘ w) (F p) = partialU S G p at hU
  change partialV E (G ∘ w) (F p) = (b*(-p.2)^(b-1))⁻¹*partialV S G p at hV
  rw [Model2.partialU_subset hSR hS hp hDiff] at hU
  rw [Model2.partialV_subset hSR hS hp hDiff] at hV
  have hjac : (b*(-p.2)^(b-1))⁻¹ = 2*m*|p.2|^(d^2) := by
    have H := firstStripPower_reciprocalJacobian (v := p.2) ha1
    have hIndex : 1/(2*m) = b := firstStripPower_exponent ha1
    change 2*m*|p.2|^(d^2) = ((1/(2*m))*|p.2|^(1/(2*m)-1))⁻¹ at H
    rw [hIndex,abs_of_neg hv] at H
    simpa only [abs_of_neg hv] using H.symm
  have hpow : |p.2|^(d^2)*|p.2|^(-(1/2:ℝ)) = |(F p).2|^(m-1) := by
    have hvEq : |(F p).2| = |p.2|^b := by
      dsimp [F,negativePowerChart]
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hv.le) _),abs_of_neg hv]
    rw [hvEq,← Real.rpow_mul hv0.le,← Real.rpow_add hv0]
    congr 1
    have hIndex : b*m = 1/2 := by
      change b*(1/(2*b)) = 1/2
      field_simp [hb.ne']
    nlinarith only [hIndex,show b = 1-d^2 from rfl]
  obtain ⟨hOut,hIn⟩ := hBounds p (hSR hp)
  rw [hUeq hq,hVeq hq,hU,hV,hjac]
  refine ⟨hIn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),?_⟩
  · nlinarith only [mul_nonneg (show 0 ≤ 2*n-1 by linarith only [hn]) hP]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*m*|p.2|^(d^2))]
  calc
    _ ≤ (2*m*|p.2|^(d^2))*(P*(|p.1|^(-(1/2):ℝ))*|p.2|^(-(1/2:ℝ))) := by
      exact mul_le_mul_of_nonneg_left (hOut.trans_eq (by ring)) (by positivity)
    _ = (2*m*P)*(|p.1|^(-(1/2):ℝ))*|(F p).2|^(m-1) := by rw [← hpow]; ring
    _ ≤ _ := by gcongr

end CriticalCollapse.Prio12
