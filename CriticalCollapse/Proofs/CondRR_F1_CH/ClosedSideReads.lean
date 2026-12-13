module

public import CriticalCollapse.Proofs.CondRR_F1_CH.SideGeometry
public import CriticalCollapse.Proofs.CondRR_F1_CH.SideTransport
public import CriticalCollapse.Proofs.CondRR_F1_CH.ClosedSideChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set Gt36 RrChainB RrChainC

/-- The closed-side field equations, L2 transport and Bondi identities
on a power strip clipped at one outgoing coordinate. The empty side
is allowed. The transformed fields use the inverse of the full chart. -/
theorem rrF1Ch_readsOnClosedCut
    {Λ uIn t z σ Vend : ℝ} {T : Set (ℝ × ℝ)}
    {H curve curveInv : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hT : T = {q : ℝ × ℝ | q.1 ∈ Icc uIn t ∧ curve q.1 ≤ q.2 ∧ q.2 ≤ Vend})
    (hClosed : IsClosed T) (hConvex : Convex ℝ T) (hDense : T ⊆ closure (interior T))
    (hMono : StrictMonoOn curve (Icc uIn t))
    (hMatch : ∀ q ∈ T, let s := curveInv q.2
      s ∈ Icc uIn t ∧ q.1 ≤ s ∧ curve s = q.2)
    (hz : z < σ) (hσ : σ < Vend)
    (hMap : MapsTo Prod.snd T (Icc z Vend))
    (hH : ContinuousOn H (Icc z Vend))
    (hSol : IsDoubleNullSolution 3 Λ T Ω r φ)
    (right : Bool) :
    let J := if right then Icc σ Vend else Icc z σ
    let U := Prod.snd ⁻¹' (if right then Ioi σ else Iio σ)
    let B := closure (T ∩ U)
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let D := F '' B
    let inv := Function.invFunOn χ (Icc z Vend)
    let w := fun q : ℝ × ℝ => (q.1, inv q.2)
    let rHat := r ∘ w
    let φHat := φ ∘ w
    let ΩHat := fun q => Ω (w q) * Real.exp (-H (inv q.2))
    ContDiffOn ℝ 3 H J →
      IsDoubleNullSolution 3 Λ D ΩHat rHat φHat ∧
        ∀ q ∈ B,
          let s := curveInv q.2
          let L := fun y => Real.log (Ω y)
          let Q := fun y => (Λ/2)*Ω y-partialU B φ y*partialV B φ y
          (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
            ((partialV B)^[k] L) q-iteratedDerivWithin k H J q.2 =
              ((partialV B)^[k] L) (s,q.2)-iteratedDerivWithin k H J q.2 +
                ∫ x in s..q.1, ((partialV B)^[k-1] Q) (x,q.2)) ∧
          (∀ k : ℕ, k ≤ 3 →
            let radial := radialOperator B r
            let radialHat := radialOperator D rHat
            (radialHat^[k] (bondiGamma D ΩHat rHat)) (F q) =
              (radial^[k] (bondiGamma B Ω r)) q ∧
            (radialHat^[k] (bondiGammabar D rHat)) (F q) =
              (radial^[k] (bondiGammabar B r)) q ∧
            (radialHat^[k] φHat) (F q) = (radial^[k] φ) q ∧
            (radialHat^[k] (partialU D φHat)) (F q) =
              (radial^[k] (partialU B φ)) q) := by
  intro J U B χ F D inv w rHat φHat ΩHat hSmooth
  have hSub : B ⊆ T := closure_minimal inter_subset_left hClosed
  have hU : IsOpen U := by
    cases right
    · exact isOpen_Iio.preimage continuous_snd
    · exact isOpen_Ioi.preimage continuous_snd
  have hConvexU : Convex ℝ U := by
    cases right
    · exact (convex_Iio σ).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    · exact (convex_Ioi σ).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hSolB := Model2.isDoubleNullSolution_mono hSol hSub
    (rrF1Ch_closedCutUniqueDiff hConvex hDense hU hConvexU)
  let lo := if right then σ else z
  let hi := if right then Vend else σ
  have hJ : J = Icc lo hi := by cases right <;> rfl
  have hlt : lo < hi := by cases right <;> assumption
  have hJsub : J ⊆ Icc z Vend := by
    cases right
    · exact fun _ hx => ⟨hx.1, hx.2.trans hσ.le⟩
    · exact fun _ hx => ⟨hz.le.trans hx.1, hx.2⟩
  have hBJ : MapsTo Prod.snd B J := by
    cases right
    · have hUpper : B ⊆ Prod.snd ⁻¹' Iic σ :=
        closure_minimal (fun _ hp => hp.2.le) (isClosed_Iic.preimage continuous_snd)
      exact fun _ hp => ⟨(hMap (hSub hp)).1, hUpper hp⟩
    · have hLower : B ⊆ Prod.snd ⁻¹' Ici σ :=
        closure_minimal (fun _ hp => hp.2.le) (isClosed_Ici.preimage continuous_snd)
      exact fun _ hp => ⟨hLower hp, (hMap (hSub hp)).2⟩
  have hOrd : J.OrdConnected := hJ.symm ▸ ordConnected_Icc
  have hNt : J.Nontrivial := by
    rw [hJ]
    exact ⟨lo, ⟨le_rfl,hlt.le⟩, hi, ⟨hlt.le,le_rfl⟩, hlt.ne⟩
  obtain ⟨hCorrect, hBondi⟩ := rrF1Ch_closedSideSolutionAndBondi
    (hz.trans hσ) hH hJsub hOrd hNt hSmooth hBJ hSolB
  refine ⟨hCorrect, ?_⟩
  intro q hq s L Q
  refine ⟨?_, fun k _ => hBondi q hq k⟩
  intro k hk hK
  have hNonempty : (T ∩ U).Nonempty := by
    by_contra hEmpty
    have h : T ∩ U = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
    have : q ∈ closure (T ∩ U) := hq
    rw [h, closure_empty] at this
    exact this
  have hCut : B = T ∩ Prod.snd ⁻¹' J := by
    cases right
    · let l := ContinuousLinearMap.snd ℝ ℝ ℝ
      have h := rrF1Ch_closeHalfspace (L := l) hClosed hConvex hNonempty
      change B = T ∩ Prod.snd ⁻¹' Iic σ at h
      rw [h]
      exact Subset.antisymm (fun _ hp => ⟨hp.1, (hMap hp.1).1, hp.2⟩)
        (fun _ hp => ⟨hp.1, hp.2.2⟩)
    · let l := -(ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hStrict : T ∩ l ⁻¹' Iio (-σ) = T ∩ U := by
        ext p
        change p ∈ T ∧ -p.2 < -σ ↔ p ∈ T ∧ σ < p.2
        rw [neg_lt_neg_iff]
      have h := rrF1Ch_closeHalfspace (L := l) hClosed hConvex
        (hStrict.symm ▸ hNonempty)
      rw [hStrict] at h
      change B = T ∩ Prod.snd ⁻¹' Icc σ Vend
      rw [show B = _ from h]
      apply Subset.antisymm
      · intro p hp
        exact ⟨hp.1, neg_le_neg_iff.mp hp.2, (hMap hp.1).2⟩
      · intro p hp
        exact ⟨hp.1, neg_le_neg hp.2.1⟩
  have hCarrier : B = {p : ℝ × ℝ | p.1 ∈ Icc uIn t ∧
      curve p.1 ≤ p.2 ∧ p.2 ∈ Icc lo hi} := by
    rw [hCut, hJ, hT]
    ext p
    constructor
    · exact fun hp => ⟨hp.1.1, hp.1.2.1, hp.2⟩
    · intro hp
      have hv := hJsub (hJ.symm ▸ hp.2.2)
      exact ⟨⟨hp.1, hp.2.1, hv.2⟩, hp.2.2⟩
  obtain ⟨hs, hus, hCurve⟩ := hMatch q (hSub hq)
  have hqt : q ∈ {p : ℝ × ℝ | p.1 ∈ Icc uIn t ∧ curve p.1 ≤ p.2 ∧ p.2 ≤ Vend} :=
    hT ▸ hSub hq
  have hu : q.1 ∈ Icc uIn s := ⟨hqt.1.1, hus⟩
  have hV : curve s ∈ Icc lo hi := hCurve.symm ▸ (hJ ▸ hBJ hq)
  have hL2 := rrF1Ch_lapseTransportOnClippedStrip (Λ := Λ) (J := J)
    (Ω := Ω) (r := r) (φ := φ) H hMono hs hu hlt hV hk hK (hCarrier ▸ hSolB)
  rw [← hCarrier, hCurve] at hL2
  exact hL2

end CriticalCollapse.Cond
