module

public import CriticalCollapse.Proofs.Gc226.ConeBarThird
public import CriticalCollapse.Proofs.Znorm186.ClassesH2
public import CriticalCollapse.Proofs.Znorm186.WordSizes

@[expose] public section
namespace CriticalCollapse.Near256
open Set ZClass CtxGs187 Ctx202 CentreExt BdBondi Loc4 Loc4b ReadyD179 Znorm186
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR: restriction of the
order-n unweighted part of Z to an outgoing cone controls its classical
within-interval n-th derivative. -/
theorem cone_holder_le_zTop {n : ℕ} {α u b : ℝ} {S : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℝ} (hα : 1/2 ≤ α) (hab : u < b)
    (hS : UniqueDiffOn ℝ S) (hF : ContDiffOn ℝ n F S)
    (hmap : MapsTo (outgoingTracePoint u) (Icc u b) S) :
    holderSemi1 (α-1/2) (Icc u b)
      (iteratedDerivWithin n (outgoingTrace F u) (Icc u b)) ≤ zTop n α S F := by
  by_cases hZ : zTop n α S F = ⊤
  · rw [hZ]; exact le_top
  let Z := (zTop n α S F).toReal
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have heZ : ENNReal.ofReal Z = zTop n α S F := ENNReal.ofReal_toReal hZ
  have hwords : ∀ d : Fin n → Fin 2,
      holderSemi (α-1/2) S (fun p => fieldPartial n S F p d) ≤ ENNReal.ofReal Z := by
    intro d
    have he : EqOn (fun p => fieldPartial n S F p d)
        (Flat.flatWordDerivative S (C3Ab3Full.fieldWord d) F) S :=
      fun p hp => C3Ab3Full.fieldPartial_eq_word hS hF n le_rfl d p hp
    have hz := word_zSemi_le_zTop S α (C3Ab3Full.fieldWord d) F
    simp only [C3Ab3Full.fieldWord, List.length_reverse, List.length_ofFn] at hz
    rw [heZ]
    have hc := C3Ab3Full.zSemi_congr (α := α) he
    exact le_self_add.trans (hc.le.trans hz)
  have hγ : ∀ s, HasDerivAt (outgoingTracePoint u) ((1/2:ℝ),(1/2:ℝ)) s := by
    intro s
    exact (((hasDerivAt_id s).sub_const u).div_const 2).prodMk
      (((hasDerivAt_id s).const_add u).div_const 2)
  have hexp : ∀ s ∈ Icc u b,
      iteratedDerivWithin n (outgoingTrace F u) (Icc u b) s =
        (1/2:ℝ)^n * ∑ d : Fin n → Fin 2, fieldPartial n S F (outgoingTracePoint u s) d := by
    intro s hs
    change iteratedDerivWithin n (F ∘ outgoingTracePoint u) (Icc u b) s = _
    rw [Gc226.line_iteratedDerivWithin hS hF hab hγ hmap n le_rfl s hs,
      multilinear_halfDiag]
    rfl
  have hdist : ∀ x y : ℝ, zDist (outgoingTracePoint u x) (outgoingTracePoint u y) ≤ |x-y| := by
    intro x y
    apply (Real.sqrt_le_iff).mpr
    refine ⟨abs_nonneg _, ?_⟩
    dsimp [outgoingTracePoint]
    nlinarith [sq_nonneg (x-y), sq_abs (x-y)]
  rw [← heZ]
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  apply iSup_le
  intro hxy
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)).mpr
  rw [hexp x hx, hexp y hy, ← mul_sub, ← Finset.sum_sub_distrib]
  apply abs_half_pow_sum_le
  intro d
  have hH := hwords d
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH
  have hb := abs_sub_le_holderSemi hfin (hmap hx) (hmap hy)
  have hHreal := ENNReal.toReal_le_of_le_ofReal hZ0 hH
  have hp := Real.rpow_le_rpow (zDist_nonneg _ _) (hdist x y) (sub_nonneg.mpr hα)
  exact hb.trans (mul_le_mul hHreal hp (Real.rpow_nonneg (zDist_nonneg _ _) _) hZ0)

/-- Graph node CTX-NEAR: the barred third cone-radius
Hölder seminorm is at most Z₂ of the actual normalized fields. -/
theorem ctxNear_coneBar_third_holder {Λ R a u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hα : 1/2 ≤ α) (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) ≤ zTwoCn α Ω r φ u₁ ℓ := by
  obtain ⟨hlen,htri,-,hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  let δ := cnConeLength r u₁ ℓ
  let X := cnTriple Ω r φ u₁ ℓ
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ δ := by
    rw [htri]; exact C3Gauge.loc4Gauge_deltaJ _ _
  have hf : (fun vb => cnField r u₁ ℓ r (u₁,vb)) = outgoingTrace X.1 u₁ := by
    funext v
    simp only [X, cnTriple, outgoingTrace, pullbackRhoT, rhoTInv, outgoingTracePoint,
      Function.comp_apply]
    congr 1; ext <;> ring
  rw [hf]
  have hmap : MapsTo (outgoingTracePoint u₁) (Icc u₁ (u₁+δ)) (deltaJ u₁ δ) := by
    intro s hs
    dsimp [outgoingTracePoint, deltaJ]
    exact ⟨by linarith [hs.1], by linarith [hs.2], by linarith, by linarith [hs.2]⟩
  have hh := cone_holder_le_zTop hα (show u₁ < u₁+δ by linarith)
    (uniqueDiffOn_deltaJ u₁ hlen) hclass.1 hmap
  apply hh.trans
  unfold zTwoCn CtxSmall.levelTwoSize
  rw [Znorm186.weightedSize_eq_zTop, hE]
  exact le_self_add.trans le_self_add

/-- Graph node CTX-NEAR: the barred second cone-radius
Hölder seminorm is at most Z₁ of the actual normalized fields. -/
theorem ctxNear_coneBar_second_holder {Λ R a u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hα : 1/2 ≤ α) (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
      (iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
        (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) ≤ zOneCn α Ω r φ u₁ ℓ := by
  obtain ⟨hlen,htri,-,hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  let δ := cnConeLength r u₁ ℓ
  let X := cnTriple Ω r φ u₁ ℓ
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ δ := by
    rw [htri]; exact C3Gauge.loc4Gauge_deltaJ _ _
  have hf : (fun vb => cnField r u₁ ℓ r (u₁,vb)) = outgoingTrace X.1 u₁ := by
    funext v
    simp only [X, cnTriple, outgoingTrace, pullbackRhoT, rhoTInv, outgoingTracePoint,
      Function.comp_apply]
    congr 1; ext <;> ring
  rw [hf]
  have hmap : MapsTo (outgoingTracePoint u₁) (Icc u₁ (u₁+δ)) (deltaJ u₁ δ) := by
    intro s hs
    dsimp [outgoingTracePoint, deltaJ]
    exact ⟨by linarith [hs.1], by linarith [hs.2], by linarith, by linarith [hs.2]⟩
  have hh := cone_holder_le_zTop (n := 2) hα (show u₁ < u₁+δ by linarith)
    (uniqueDiffOn_deltaJ u₁ hlen) (hclass.1.of_le (by norm_num)) hmap
  apply hh.trans
  unfold zOneCn CtxSmall.levelOneSize
  rw [Znorm186.weightedSize_eq_zTop, hE]
  exact le_self_add.trans le_self_add

end CriticalCollapse.Near256
