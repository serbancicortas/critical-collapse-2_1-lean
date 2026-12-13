module

public import CriticalCollapse.Proofs.Goursat.GT10
public import CriticalCollapse.Proofs.GGGou2.Full

@[expose] public section

namespace CriticalCollapse.Gt10Ck

open Set Goursat GGGou2

/-- Graph node GT-10#ck-persistence (GENERAL-THEORY L.326, L.352-358;
GTCONT-GAPS L.92-95, L.182-185): the identified C¹ fixed point of the
landed Goursat map satisfies both integral identities with canonical
within-rectangle derivatives. No extra regularity or mixed equation is assumed. -/
theorem integralWaveSolution_of_fixedPoint {Λ u₀ u₁ v₀ v₁ : ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    {Y : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hC1 : ContDiffOn ℝ 1 (fun p => (Y p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hder : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasFDerivWithinAt (fun q => (Y q).1) (dUV (Y p).2.1 (Y p).2.2)
        (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) p)
    (hfix : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y p = Y p) :
    IsIntegralWaveSolution Λ u₀ u₁ v₀ v₁ (fun p => (Y p).1) := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  let X := fun p => (Y p).1
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex
    ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  have hU : ∀ p ∈ Q, vectorU Q X p = (Y p).2.1 := by
    intro p hp
    unfold vectorU
    rw [(hder p hp).fderivWithin (hQ p hp)]
    exact dUV_apply_10 _ _
  have hV : ∀ p ∈ Q, vectorV Q X p = (Y p).2.2 := by
    intro p hp
    unfold vectorV
    rw [(hder p hp).fderivWithin (hQ p hp)]
    exact dUV_apply_01 _ _
  have hF : ∀ p ∈ Q,
      waveF Λ (X p) (vectorU Q X p) (vectorV Q X p) = waveG Λ (Y p) := by
    intro p hp
    rw [hU p hp, hV p hp]
    rfl
  refine ⟨hC1, ?_, ?_⟩
  · intro p hp
    have hbase : vectorU Q X (p.1, v₀) = XB' p.1 := by
      rw [hU (p.1, v₀) ⟨hp.1, left_mem_uIcc⟩]
      have h := congrArg (fun z => z.2.1) (hfix (p.1, v₀) ⟨hp.1, left_mem_uIcc⟩)
      simpa only [goursatMap, intervalIntegral.integral_same, add_zero] using h.symm
    change vectorU Q X p = vectorU Q X (p.1, v₀) + _
    rw [hU p hp, hbase]
    have h := congrArg (fun z => z.2.1) (hfix p hp)
    change XB' p.1 + (∫ t in v₀..p.2, waveG Λ (Y (p.1, t))) = (Y p).2.1 at h
    rw [← h]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    exact (hF (p.1, t) ⟨hp.1, (uIcc_subset_uIcc left_mem_uIcc hp.2) ht⟩).symm
  · intro p hp
    have hbase : vectorV Q X (u₀, p.2) = XL' p.2 := by
      rw [hV (u₀, p.2) ⟨left_mem_uIcc, hp.2⟩]
      have h := congrArg (fun z => z.2.2) (hfix (u₀, p.2) ⟨left_mem_uIcc, hp.2⟩)
      simpa only [goursatMap, intervalIntegral.integral_same, add_zero] using h.symm
    change vectorV Q X p = vectorV Q X (u₀, p.2) + _
    rw [hV p hp, hbase]
    have h := congrArg (fun z => z.2.2) (hfix p hp)
    change XL' p.2 + (∫ s in u₀..p.1, waveG Λ (Y (s, p.2))) = (Y p).2.2 at h
    rw [← h]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    exact (hF (s, p.2) ⟨(uIcc_subset_uIcc left_mem_uIcc hp.1) hs, hp.2⟩).symm

end CriticalCollapse.Gt10Ck
