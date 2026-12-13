module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.EpsChainB.FirstStripApproximationTransfer
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Elem NCData EpsChainB RrChainC DoubleNull

/-- RR64B-CLOSE §3.1 (T4). Transfer the two physical gradient bounds
to a covered subset of the first-strip power chart. The approximation
and its derivatives use the actual closed strip and covered domains. -/
theorem rr64b1_finitePowerGradient {c Λ eps uIn n P : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hn : 4 ≤ n) (hP : 0 ≤ P)
    (ha : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    (hmn : 1/(2*(1-(cEps c eps)^2)) ≤ n)
    {G : ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ)} :
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let S := firstStrip c Λ uIn eps
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let E := F '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let Φ := G ∘ w
    UniqueDiffOn ℝ S → T ⊆ E → UniqueDiffOn ℝ T → ContDiffOn ℝ 2 G S →
    (∀ p ∈ S, |partialU S G p| ≤ P*|p.1|⁻¹ ∧
      |partialV S G p| ≤ P*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ))) →
    ContDiffOn ℝ 2 Φ T ∧ ∀ q ∈ T,
      |partialU T Φ q| ≤ (2*n*P)*|q.1|⁻¹ ∧
      |partialV T Φ q| ≤ (2*n*P)*(|q.1|^(-(1/2):ℝ)*|q.2|^(m-1)) := by
  intro d b m S F E w Φ hS hTE hT hG hBounds
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have hb : 0 < b := sub_pos.mpr ha₁
  have hNeg (q : ℝ × ℝ) (hq : q ∈ S) : q.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he hd q hq
  have hwF (q : ℝ × ℝ) (hq : q ∈ S) : w (F q) = q := by
    simp only [F,w,negativePowerChart_inverse hb.ne' (hNeg q hq),Prod.eta]
  have hEN : MapsTo Prod.snd E (Iio (0:ℝ)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact (negativePowerChart_diffeomorphism hb 1).mapsTo (hNeg p hp)
  have hw : ContDiffOn ℝ 2 w E :=
    contDiffOn_fst.prodMk ((negativePowerChart_contDiffOn b⁻¹ 2).comp contDiffOn_snd hEN)
  have hwMaps : MapsTo w E S := by
    rintro _ ⟨p,hp,rfl⟩
    rwa [hwF p hp]
  have hReg : ContDiffOn ℝ 2 Φ E := hG.comp hw hwMaps
  refine ⟨hReg.mono hTE,?_⟩
  intro q hq
  have hqE := hTE hq
  have hDiff := hReg.differentiableOn (by norm_num) q hqE
  rw [Model2.partialU_subset hTE hT hq hDiff,Model2.partialV_subset hTE hT hq hDiff]
  obtain ⟨p,hp,rfl⟩ := hqE
  have hv := hNeg p hp
  have hv₀ := abs_pos.mpr hv.ne
  obtain ⟨hU,hV⟩ := negativePowerChart_partials hb hNeg hS hp
    (hG.differentiableOn (by norm_num) p hp)
  change partialU E Φ (F p) = partialU S G p at hU
  change partialV E Φ (F p) = (b*(-p.2)^(b-1))⁻¹*partialV S G p at hV
  have hJac : (b*(-p.2)^(b-1))⁻¹ = 2*m*|p.2|^(d^2) := by
    have H := firstStripPower_reciprocalJacobian (v := p.2) ha₁
    have hIndex : 1/(2*m) = b := firstStripPower_exponent ha₁
    change 2*m*|p.2|^(d^2) = ((1/(2*m))*|p.2|^(1/(2*m)-1))⁻¹ at H
    rw [hIndex,abs_of_neg hv] at H
    simpa only [abs_of_neg hv] using H.symm
  have hPow : |p.2|^(d^2)*|p.2|^(-(1/2):ℝ) = |(F p).2|^(m-1) := by
    have hAbs : |(F p).2| = |p.2|^b := by
      dsimp [F,negativePowerChart]
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hv.le) _),abs_of_neg hv]
    rw [hAbs,← Real.rpow_mul hv₀.le,← Real.rpow_add hv₀]
    congr 1
    have hIndex : b*m = 1/2 := by
      change b*(1/(2*b)) = 1/2
      field_simp [hb.ne']
    nlinarith only [hIndex,show b = 1-d^2 from rfl]
  obtain ⟨hIn,hOut⟩ := hBounds p hp
  rw [hU,hV,hJac]
  refine ⟨hIn.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),?_⟩
  · nlinarith only [mul_nonneg (show 0 ≤ 2*n-1 by linarith only [hn]) hP]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*m*|p.2|^(d^2))]
  calc
    _ ≤ (2*m*|p.2|^(d^2))*(P*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ))) :=
      mul_le_mul_of_nonneg_left hOut (by positivity)
    _ = (2*m*P)*(|p.1|^(-(1/2):ℝ)*|(F p).2|^(m-1)) := by rw [← hPow]; ring
    _ ≤ _ := by gcongr

end CriticalCollapse.RrChainD
