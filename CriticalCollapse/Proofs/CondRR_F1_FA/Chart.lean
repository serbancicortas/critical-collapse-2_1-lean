module

public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.RrChainB.ChartSubinterval
public import CriticalCollapse.Proofs.RrChainC.MatchingConeChartAgreement

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull RrChainB

set_option autoImplicit false

/-- The global C² chart conversion for the outgoing second jet in F-A.
Only one continuous derivative of the anomaly on the carrier interval is
needed. In particular this covers the upper null edge. -/
theorem rrF1FA_second_chart {T : Set (ℝ × ℝ)} {H : ℝ → ℝ} {z V : ℝ}
    {f : ℝ × ℝ → ℝ} (hz : z < V) (hT : UniqueDiffOn ℝ T)
    (hf : ContDiffOn ℝ 2 f T) (hH : ContDiffOn ℝ 1 H (Icc z V))
    (hMap : MapsTo Prod.snd T (Icc z V)) :
    let J := Icc z V
    let χ := renormalizedV H V
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let E := F '' T
    let inv := Function.invFunOn χ J
    let fHat := fun q : ℝ × ℝ => f (q.1, inv q.2)
    ∀ q ∈ T,
      partialV T (partialV T f) q =
        Real.exp (2*H q.2)*partialV E (partialV E fHat) (F q) +
          derivWithin H J q.2*partialV T f q := by
  intro J χ F E inv fHat
  have hU := uniqueDiffOn_Icc hz
  have hχ x (hx : x ∈ J) : HasDerivWithinAt χ (Real.exp (H x)) J x :=
    rrF1ChDef_hasDerivWithinAt hH.continuousOn hx
  let L := Icc (χ z) (χ V)
  have hChart : IsIncrDiffeoOn 2 χ inv J L :=
    rrF1ChDef_subintervalDiffeomorphism hz 1 hH hχ
  have hId : IsIncrDiffeoOn 2 (id : ℝ → ℝ) id univ univ := {
    ordConnected := ordConnected_univ
    ordConnected' := ordConnected_univ
    nontrivial := nontrivial_univ
    mapsTo := fun _ _ => mem_univ _
    mapsTo_inv := fun _ _ => mem_univ _
    leftInvOn := fun _ _ => rfl
    rightInvOn := fun _ _ => rfl
    contDiffOn := contDiffOn_id
    contDiffOn_inv := contDiffOn_id
    strictMonoOn := strictMono_id.strictMonoOn _
  }
  let ρ : IsNullReparam 2 id id χ inv univ univ J L T E :=
    ⟨hId,hChart,fun q hq => ⟨mem_univ q.1,hMap hq⟩,rfl⟩
  let g := fun q : ℝ × ℝ => Real.exp (-H q.2)
  have hInv q (hq : q ∈ T) : derivWithin inv L (χ q.2) = g q := by
    rw [hChart.derivWithin_inv_eq (by norm_num) (hChart.mapsTo (hMap hq)),
      hChart.leftInvOn (hMap hq), (hχ _ (hMap hq)).derivWithin (hU _ (hMap hq))]
    simp only [g, Real.exp_neg]
  have hFirst q (hq : q ∈ T) : partialV E fHat (F q) = g q*partialV T f q := by
    have hEq p (hp : p ∈ T) : fHat (F p) = f p := by
      change f (p.1,inv (χ p.2)) = _
      rw [hChart.leftInvOn (hMap hp)]
    have h := (partials_r_of_reparam (k := 1) ρ le_rfl hT (hf.of_le (by norm_num)) hEq hq).2
    change partialV E fHat (F q) = _ at h
    rwa [hInv q hq] at h
  have hg : ContDiffOn ℝ 1 g T :=
    (hH.comp contDiffOn_snd hMap).neg.exp
  let b := fun q : ℝ × ℝ => g q*partialV T f q
  have hb : ContDiffOn ℝ 1 b T := hg.mul (contDiffOn_partialV hf hT)
  intro q hq
  have hSecond := (partials_r_of_reparam (k := 1) ρ le_rfl hT hb hFirst hq).2
  change partialV E (partialV E fHat) (F q) = _ at hSecond
  rw [hInv q hq] at hSecond
  have hgd : HasFDerivWithinAt g
      (-((g q * derivWithin H J q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) T q := by
    have hd := ((hH.differentiableOn one_ne_zero _ (hMap hq)).hasDerivWithinAt.comp_hasFDerivWithinAt
      q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasFDerivWithinAt hMap).neg.exp
    simpa [g, smul_smul, neg_smul, neg_mul, mul_comm, mul_left_comm] using hd
  have hgV : partialV T g q = -g q * derivWithin H J q.2 := by
    rw [partialV_eq_of_hasFDerivWithinAt hgd (hT q hq)]
    simp
  dsimp only [b] at hSecond
  rw [partialV_mul (hT q hq) hgd.differentiableWithinAt
    (differentiableWithinAt_partialV hf hT hq), hgV] at hSecond
  rw [hSecond]
  have hexp : Real.exp (2*H q.2)*g q*g q = 1 := by
    dsimp only [g]
    rw [← Real.exp_add,← Real.exp_add,show 2*H q.2 + -H q.2 + -H q.2 = 0 by ring,Real.exp_zero]
  linear_combination
    (-partialV T (partialV T f) q + derivWithin H J q.2 * partialV T f q) * hexp

end CriticalCollapse.Cond
