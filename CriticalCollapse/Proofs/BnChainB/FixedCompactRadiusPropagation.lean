module

public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation
public import CriticalCollapse.Proofs.BnChainB.CommonChartRadius

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 BnChainA DoubleNull Geom

/-- Graph node BNCD-R (BNCD-CLOSE §3.2). Take the positive minimum of
the background's outgoing radius derivative in the fixed common
coordinate over a compact polygon containing all matching cones.
Apply BND-POSp with the unchanged radius datum. The same constant
works for all closed retained exterior cutoffs in that polygon. -/
theorem bncdR_propagate_across_compact_common_cones {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn s₁ s₂ vStar V₀ : ℝ}
    (hΛ : Λ < 0) (hu : uIn < s₁) (hord : s₁ ≤ s₂) (hEarly : s₂ ≤ vStar)
    (hStar : vStar < 0) (hV₀ : 0 ≤ V₀) {R : ℝ × ℝ → ℝ}
    (hR : ContDiffOn ℝ 4 R (b0P n uIn V₀))
    (hDiff : UniqueDiffOn ℝ (b0P n uIn V₀))
    (hPos : ∀ p ∈ b0P n uIn V₀, 0 < partialV (b0P n uIn V₀) R p) :
    let H := bnc01CommonCoordinate n vStar
    ∃ m > (0 : ℝ),
    ∀ t ∈ Icc s₁ s₂, ∀ B ∈ Icc 0 V₀, ∀ (Ω r φ : ℝ × ℝ → ℝ) (a : ℝ → ℝ),
    let Q := kM uIn t (H B)
    IsDoubleNullSolution 3 Λ Q Ω r φ →
    (∀ u ∈ Icc uIn t, r (u,u) = 0 ∧ partialV Q r (u,u) = 1/2 ∧
      Ω (u,u) = 1 ∧ φ (u,u) = a u) →
    (∀ V ∈ Icc (b0VGamma n t) B, r (t,H V) = R (t,V)) →
    ∀ p ∈ Q, m ≤ partialV Q r p ∧ m*(p.2-p.1) ≤ r p ∧
      ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r p := by
  intro H
  let J := Icc (b0VGamma n uIn) V₀
  let X := Icc uIn (H V₀)
  let F := Function.invFunOn H J
  let K := kM s₁ s₂ (H V₀)
  have hMono := (bnc01_common_smooth hn hStar).2.1
  have hFull := (bndO1_source_chart hn (hu.trans_le hord) hEarly hStar hV₀).2
  have hToFull : K ⊆ kM uIn s₂ (H V₀) :=
    fun _ hp => ⟨hu.le.trans hp.1,hp.2⟩
  have hToX : MapsTo Prod.snd K X :=
    fun p hp => ⟨(hu.le.trans hp.1).trans hp.2.2.1,hp.2.2.2⟩
  have hMap : MapsTo (fun p : ℝ × ℝ => (p.1,F p.2)) K (b0P n uIn V₀) := by
    intro p hp
    have h := (hFull.mem (hToFull hp)).1
    exact ⟨h.1,h.2.1.trans_lt (hEarly.trans_lt hStar),h.2.2⟩
  have hF := hFull.hg.contDiffOn_inv
  have hFC : ContinuousOn (fun p : ℝ × ℝ => (p.1,F p.2)) K :=
    continuousOn_fst.prodMk (hF.continuousOn.comp continuousOn_snd hToX)
  let g := fun p : ℝ × ℝ => partialV (b0P n uIn V₀) R (p.1,F p.2) * derivWithin F X p.2
  have hGC : ContinuousOn g K := by
    apply ContinuousOn.mul
    · exact (Calc.contDiffOn_partialV hDiff hR).continuousOn.comp hFC hMap
    · exact (hF.continuousOn_derivWithin hFull.hg.uniqueDiffOn' (by norm_num)).comp
        continuousOn_snd hToX
  have hTop : s₂ < H V₀ := by
    rw [← (show H (b0VGamma n s₂) = s₂ from bnc01_common_centre hn hStar hEarly)]
    exact hMono ((b0Vchart_neg (hEarly.trans_lt hStar)).trans_le hV₀)
  obtain ⟨p₀,hp₀,hMin⟩ := (isCompact_kM s₁ s₂ (H V₀)).exists_isMinOn
    ⟨(s₁,s₁),le_rfl,hord,le_rfl,hord.trans hTop.le⟩ hGC
  have hJpos : 0 < g p₀ :=
    mul_pos (hPos _ (hMap hp₀)) (hFull.hg.symm.derivWithin_pos (by norm_num) (hToX hp₀))
  let m := min (1/2) (g p₀)
  refine ⟨m,lt_min (by norm_num) hJpos,?_⟩
  intro t ht B hB Ω r φ a Q hSol hC hDatum
  have huT := hu.trans_le ht.1
  have hCen : H (b0VGamma n t) = t :=
    bnc01_common_centre hn hStar (ht.2.trans hEarly)
  have hWB : t < H B := by
    rw [← hCen]
    exact hMono ((b0Vchart_neg (ht.2.trans_lt (hEarly.trans_lt hStar))).trans_le hB.1)
  let Y := Icc t (H B)
  have hYX : Y ⊆ X :=
    Icc_subset_Icc huT.le (hMono.monotone hB.2)
  have hYK (x : ℝ) (hx : x ∈ Y) : (t,x) ∈ K :=
    ⟨ht.1,ht.2,hx.1,hx.2.trans (hMono.monotone hB.2)⟩
  have hDatumEq : EqOn (fun x => r (t,x)) (fun x => R (t,F x)) Y := by
    intro x hx
    have he : H (F x) = x := hFull.hg.rightInvOn (hYX hx)
    have hfx : F x ∈ Icc (b0VGamma n t) B := by
      refine ⟨hMono.le_iff_le.mp ?_,hMono.le_iff_le.mp ?_⟩
      · exact hCen.trans_le (hx.1.trans_eq he.symm)
      · exact he.trans_le hx.2
    have h := hDatum (F x) hfx
    rw [he] at h
    exact h
  have hTopDerivative (x : ℝ) (hx : x ∈ Y) :
      derivWithin (fun z => r (t,z)) Y x = g (t,x) := by
    have hx' := hYX hx
    have hfAt := ((hF.differentiableOn (by norm_num) x hx').hasDerivWithinAt).mono hYX
    have hline := (hasDerivWithinAt_const x Y t).prodMk hfAt
    have hrAt := (hR.differentiableOn (by norm_num) _ (hMap (hYK x hx))).hasFDerivWithinAt
    have h := hrAt.comp_hasDerivWithinAt x hline (fun z hz => hMap (hYK z hz))
    rw [derivWithin_congr hDatumEq (hDatumEq hx)]
    have hd : derivWithin (fun z => R (t,F z)) Y x =
        (fderivWithin ℝ R (b0P n uIn V₀) (t,F x)) (0,derivWithin F X x) :=
      h.derivWithin (uniqueDiffOn_Icc hWB x hx)
    rw [hd]
    unfold g partialV
    change (fderivWithin ℝ R (b0P n uIn V₀) (t,F x)) (0,derivWithin F X x) =
      (fderivWithin ℝ R (b0P n uIn V₀) (t,F x)) (0,1) * derivWithin F X x
    rw [show ((0 : ℝ),derivWithin F X x) = derivWithin F X x • ((0 : ℝ),(1 : ℝ)) by
      ext <;> simp, map_smul, smul_eq_mul, mul_comm]
  have hBound := Tr215.bndPosp hΛ huT hWB hJpos hSol
    (fun p hp he => by
      obtain ⟨u,x⟩ := p
      change u = x at he
      subst x
      exact hC u ⟨hp.1,hp.2.1⟩)
    (fun x hx => (hMin (hYK x hx)).trans_eq (hTopDerivative x hx).symm)
  intro p hp
  have h := hBound p hp
  exact ⟨h.2,h.1,fun δ _ hδ => (mul_le_mul_of_nonneg_left hδ
    (le_min (by norm_num) hJpos.le)).trans h.1⟩

end CriticalCollapse.BnChainB
