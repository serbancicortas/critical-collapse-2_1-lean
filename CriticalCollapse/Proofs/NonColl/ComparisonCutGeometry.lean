module

public import CriticalCollapse.Proofs.NonColl.ChartUnion
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.BnChainA.JacobianChart

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 BnChainA DoubleNull Elem Geom

/-- Graph nodes GT-CONT-DM6 and BNASM-B2 ( and
BNASM-CLOSE §2). Pull the comparison cutoff back by the exterior
integral coordinate before applying the BNC-01 chart. The comparison
mixed domain and the full exterior image cover the full mixed domain.
Both images include their endpoints. -/
theorem mainNoncollapsing_comparisonCutGeometry
    {n : ℕ} (hn : 1 ≤ n) {a V₀ ε vCut Vsharp : ℝ}
    {Ω r : ℝ × ℝ → ℝ}
    (ha : a < uEps ε) (ht : uEps ε < vCut) (hcut : vCut < 0)
    (hV₀ : 0 < V₀)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 r (regionExt a V₀))
    (hΩpos : ∀ V ∈ Icc 0 V₀, 0 < Ω (uEps ε,V))
    (hrpos : ∀ V ∈ Icc 0 V₀, 0 < partialV (regionExt a V₀) r (uEps ε,V))
    (hsharp : 0 < Vsharp) (hwidth : Vsharp < bnTildeV n a V₀ Ω r ε V₀) :
    let T := bnTildeV n a V₀ Ω r ε
    let H := bnc01CommonCoordinate n vCut
    let V := Function.invFunOn T (Icc 0 V₀) Vsharp
    let t := uEps ε
    let b := H V
    let X := H V₀
    V ∈ Ioo 0 V₀ ∧ T V = Vsharp ∧ t < H 0 ∧ H 0 < b ∧ b < X ∧
    (fun p : ℝ × ℝ => (p.1,H p.2)) ''
      (Icc a t ×ˢ {s ∈ Icc 0 V₀ | T s ≤ Vsharp}) =
      Icc a t ×ˢ Icc (H 0) b ∧
    (fun p : ℝ × ℝ => (p.1,H p.2)) '' (Icc a t ×ˢ Icc 0 V₀) =
      Icc a t ×ˢ Icc (H 0) X ∧
    kM a t X = kM a t b ∪ (Icc a t ×ˢ Icc (H 0) X) := by
  intro T H V t b X
  have ht0 : t < 0 := ht.trans hcut
  have hD := bn10i_coordinate_derivative (n := n) hV₀ ⟨ha.le,ht0⟩ hΩ hr hΩpos hrpos
  have hT0 : T 0 = 0 := by simp [T,bnTildeV]
  have hTc : ContinuousOn T (Icc 0 V₀) :=
    fun s hs => (hD s hs).1.continuousWithinAt
  have hTmono : StrictMonoOn T (Icc 0 V₀) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hTc
    · exact fun s hs => (hD s (interior_subset hs)).1.mono interior_subset
    · intro s hs
      unfold bnTildeJacobian
      exact Real.rpow_pos_of_pos
        (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr ht0.ne) _))
          (div_pos (hΩpos s (interior_subset hs)) (hrpos s (interior_subset hs)))) _
  have hTimage := hTc.image_Icc_of_monotoneOn hV₀.le hTmono.monotoneOn
  rw [hT0] at hTimage
  have hbij : BijOn T (Icc 0 V₀) (Icc 0 (T V₀)) := by
    rw [← hTimage]
    exact ⟨mapsTo_image _ _,hTmono.injOn,surjOn_image _ _⟩
  have hmem : Vsharp ∈ Icc 0 (T V₀) := ⟨hsharp.le,hwidth.le⟩
  have hV : V ∈ Icc 0 V₀ := hbij.surjOn.mapsTo_invFunOn hmem
  have hTV : T V = Vsharp := hbij.invOn_invFunOn.2 hmem
  have hVint : V ∈ Ioo 0 V₀ := by
    refine ⟨hV.1.lt_of_ne ?_,hV.2.lt_of_ne ?_⟩
    · intro h
      rw [← h,hT0] at hTV
      exact hsharp.ne' hTV.symm
    · intro h
      rw [h] at hTV
      exact hwidth.ne hTV.symm
  have hretained : {s ∈ Icc 0 V₀ | T s ≤ Vsharp} = Icc 0 V := by
    ext s
    constructor
    · intro hs
      exact ⟨hs.1.1, le_of_not_gt (fun h => (not_lt_of_ge (hTV.symm ▸ hs.2))
        (hTmono hV hs.1 h))⟩
    · intro hs
      have hs₀ : s ∈ Icc 0 V₀ := ⟨hs.1, hs.2.trans hV.2⟩
      exact ⟨hs₀, hTV ▸ hTmono.monotoneOn hs₀ hV hs.2⟩
  obtain ⟨hHs,hHm,_⟩ := bnc01_common_smooth hn hcut
  have htH : t < H 0 := by
    have h := hHm (b0Vchart_neg (n := n) (ht.trans hcut))
    change H (b0VGamma n t) < H 0 at h
    have hEq : H (b0VGamma n t) = t := bnc01_common_centre hn hcut ht.le
    rwa [hEq] at h
  have hκb : H 0 < b := hHm hVint.1
  have hbX : b < X := hHm hVint.2
  have himage {U : ℝ} (hU : 0 ≤ U) :
      (fun p : ℝ × ℝ => (p.1,H p.2)) '' (Icc a t ×ˢ Icc 0 U) =
        Icc a t ×ˢ Icc (H 0) (H U) := by
    let W := fun s => H s - H 0
    have hW : Continuous W := hHs.continuous.sub continuous_const
    have hmW : Monotone W := fun _ _ h => sub_le_sub_right (hHm.monotone h) _
    simpa [W] using mainNoncollapsing_exteriorChartImage (uIn := a) (uEps := t)
      (κ := H 0) (W := W) hU hW.continuousOn (hmW.monotoneOn _) (sub_self _)
  refine ⟨hVint,hTV,htH,hκb,hbX,hretained.symm ▸ himage hV.1,himage hV₀.le,?_⟩
  ext p
  constructor
  · intro hp
    by_cases h : H 0 ≤ p.2
    · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,h,hp.2.2.2⟩
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,((lt_of_not_ge h).trans hκb).le⟩
  · rintro (hp | hp)
    · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hbX.le⟩
    · exact ⟨hp.1.1,hp.1.2,hp.1.2.trans (htH.le.trans hp.2.1),hp.2.2⟩

end CriticalCollapse.NonColl
