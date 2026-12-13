module

public import CriticalCollapse.Proofs.B03265.CornerFamilyEstimate
public import CriticalCollapse.Proofs.B05274.Root
public import CriticalCollapse.Proofs.BnChainA.NeighborhoodJets

@[expose] public section
namespace CriticalCollapse.Prio9
open Set B03265 B05274 BnChainA Bnc04b GGGou2 CentreExt SmallSet2.Unique

/-- Graph node BN-07, general-reference low-order estimate: fix an arbitrary normalized C3 reference on a centre triangle.
The low-order constant and width are chosen before the incoming data and
partial solution. All four corner estimates hold with constants chosen BEFORE the reference; no logarithmic-family restriction is used. This is an analytic helper. -/
theorem bn07_uniformCornerBounds {Λ η0 KC KL : ℝ}
    (hΛ : Λ < 0) (hη0 : 0 < η0) (hKC : 0 ≤ KC)
    (hKL : 0 ≤ KL) :
    ∃ B : ℝ, 0 < B ∧ ∃ η2 : ℝ, 0 < η2 ∧ η2 ≤ η0 ∧
    ∀ (c : ℝ) (rS ωS φS : ℝ × ℝ → ℝ)
      (_hs : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0))
      (fun p => Real.exp (ωS p)) rS φS)
    (_hz : rS (c,c)=0)
    (_hu : partialU (centreTriangle (c-η0) (c+η0)) rS (c,c)=-(1/2:ℝ))
    (_hv : partialV (centreTriangle (c-η0) (c+η0)) rS (c,c)=(1/2:ℝ))
    (_n2 : Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL),
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ η2 →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω r φ →
      (∀ u ∈ Icc (c-x) c, ∀ w : List Bool, w.length ≤ 2 →
        wordPartial (cornerNullRectangle c x y) w r (u,c)=
          wordPartial (centreTriangle (c-η0) (c+η0)) w rS (u,c) ∧
        wordPartial (cornerNullRectangle c x y) w (fun p => Real.log (Ω p)) (u,c)=
          wordPartial (centreTriangle (c-η0) (c+η0)) w ωS (u,c) ∧
        wordPartial (cornerNullRectangle c x y) w φ (u,c)=
          wordPartial (centreTriangle (c-η0) (c+η0)) w φS (u,c)) →
      ContDiffOn ℝ 3 (fun t => φ (c,c+t)) (Icc 0 y) →
      ContDiffOn ℝ 3 (fun t => Real.log (Ω (c,c+t))) (Icc 0 y) →
      ContDiffOn ℝ 4 (fun t => r (c,c+t)) (Icc 0 y) →
      YClass.ckNorm 3 y (fun t => φ (c,c+t))+
        YClass.ckNorm 3 y (fun t => Real.log (Ω (c,c+t)))+
        YClass.ckNorm 4 y (fun t => r (c,c+t)) ≤ KC+1 →
      Inv.fieldCkNorm 2 (cornerNullRectangle c x y) φ+
        Inv.fieldCkNorm 2 (cornerNullRectangle c x y) (fun p => Real.log (Ω p))+
        Inv.fieldCkNorm 3 (cornerNullRectangle c x y) r ≤ B ∧
      (∀ p ∈ cornerNullRectangle c x y,
        (1/4:ℝ) ≤ -partialU (cornerNullRectangle c x y) r p ∧
        -partialU (cornerNullRectangle c x y) r p ≤ 1 ∧
        (1/4:ℝ) ≤ partialV (cornerNullRectangle c x y) r p ∧
        partialV (cornerNullRectangle c x y) r p ≤ 1) ∧
      (∀ p ∈ cornerNullRectangle c x y, (p.2-p.1)/4 ≤ r p) ∧
      (∀ p ∈ cornerNullRectangle c x y, B⁻¹ ≤ Ω p ∧ Ω p ≤ B) := by
  obtain ⟨B,hB,h⟩ := bnc0903_of_uniform_source Λ KL KC hΛ hKL hKC
  obtain ⟨η2,hη2,hη20,_,est⟩ := h η0 hη0
  refine ⟨B,hB,η2,hη2,hη20,?_⟩
  intro c rS ωS φS hs hz hu hv n2 x y hx hy hxy Ω r φ sol jets cp cw cr hn
  let T := centreTriangle (c-η0) (c+η0)
  have nf : Inv.fieldCkNorm 2 T φS ≤ KL := by
    linarith [Inv.fieldCkNorm_nonneg 2 T ωS]
  have nw : Inv.fieldCkNorm 2 T ωS ≤ KL := by
    linarith [Inv.fieldCkNorm_nonneg 2 T φS]
  apply est {0} isCompact_singleton 0 (mem_singleton 0) c x y hx hy hxy T
    (fun p => Real.exp (ωS p)) rS φS Ω r φ (GtMisc.gt19_solution_two hs)
    (LocPos.isCompact_centreTriangle _ _)
    (fun p hp => mem_closure_interior_centreTriangle (by linarith) hp) nf
    (by simpa only [Real.log_exp] using nw) hz hu hv
    (fun u hU => ⟨by linarith [hU.1],hU.2,by linarith⟩) sol
    (by simpa only [Real.log_exp] using jets) cp cw cr hn

end CriticalCollapse.Prio9
