module

public import CriticalCollapse.Proofs.CextO2.LowerGeometry
public import CriticalCollapse.Proofs.CextO2.WordBounds

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi CtxHol Loc4b

/-- An explicit low-order size for CTX-HOL in the persistence proof,
,714–716. It depends only on K, a, |Lambda|, before
any rectangle or field, and uses the landed P1 constants. -/
noncomputable def holBaseSize (K a L : ℝ) : ℝ :=
  1 + |L| + 2*|K| + 2*|lapseBound K a L| +
    4*|geometryBound K a L| + |a*K|

/-- Graph node CTX-PERS#step0 (714–716): a pair of
null derivative bounds controls each word of order one. -/
theorem first_word_bound {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {B : ℝ} {p : ℝ × ℝ} (hu : |partialU D f p| ≤ B)
    (hv : |partialV D f p| ≤ B) (d : Fin 1 → Bool) :
    |((List.ofFn d).foldr (fun b g => pd D b g) f) p| ≤ B := by
  cases hd : d 0
  · simpa [List.ofFn_succ, pd, hd] using hv
  · simpa [List.ofFn_succ, pd, hd] using hu

/-- Graph node CTX-PERS#step0 (714–716): bounds for
all four ordered second null partials control each word of order two. -/
theorem second_word_bound {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {B : ℝ} {p : ℝ × ℝ}
    (huu : |partialU D (partialU D f) p| ≤ B)
    (huv : |partialU D (partialV D f) p| ≤ B)
    (hvu : |partialV D (partialU D f) p| ≤ B)
    (hvv : |partialV D (partialV D f) p| ≤ B) (d : Fin 2 → Bool) :
    |((List.ofFn d).foldr (fun b g => pd D b g) f) p| ≤ B := by
  cases h0 : d 0 <;> cases h1 : d 1
  · simpa [List.ofFn_succ, pd, h0, h1] using hvv
  · simpa [List.ofFn_succ, pd, h0, h1] using hvu
  · simpa [List.ofFn_succ, pd, h0, h1] using huv
  · simpa [List.ofFn_succ, pd, h0, h1] using huu

/-- Graph node CTX-PERS#step0 / CTX-STRIP (714–716):
the actual source (K) and landed P1 discharge every low-order CTX-HOL premise
on each uniquely differentiable subdomain a positive distance from the centre.
The source domain D is retained until derivative restriction is proved. -/
theorem ctxPersStep0_holBaseBounds {Λ R a K δ : ℝ} {d : ℝ → ℝ}
    {D Q : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hQD : Q ⊆ lowerRegion a D) (hQ : UniqueDiffOn ℝ Q)
    (hsep : ∀ p ∈ Q, δ ≤ p.2-p.1) :
    BaseBounds Λ (δ/K) (holBaseSize K a |Λ|) Q Ω r φ := by
  let W := |lapseBound K a (|Λ|)|
  let G := |geometryBound K a (|Λ|)|
  let k := holBaseSize K a |Λ|
  have hk1 : 1 ≤ k := by
    dsimp [k, holBaseSize]
    linarith [abs_nonneg (|Λ|), abs_nonneg K, abs_nonneg (lapseBound K a |Λ|),
      abs_nonneg (geometryBound K a |Λ|), abs_nonneg (a*K)]
  have hkΛ : |Λ| ≤ k := by
    dsimp [k, holBaseSize]
    rw [abs_abs]
    linarith [abs_nonneg K, abs_nonneg (lapseBound K a |Λ|),
      abs_nonneg (geometryBound K a |Λ|), abs_nonneg (a*K)]
  have hkK : 2*|K| ≤ k := by
    dsimp [k, holBaseSize]
    linarith [abs_nonneg (|Λ|), abs_nonneg K, abs_nonneg (lapseBound K a |Λ|),
      abs_nonneg (geometryBound K a |Λ|), abs_nonneg (a*K)]
  have hkW : 2*W ≤ k := by
    dsimp [k, W, holBaseSize]
    linarith [abs_nonneg (|Λ|), abs_nonneg K, abs_nonneg (lapseBound K a |Λ|),
      abs_nonneg (geometryBound K a |Λ|), abs_nonneg (a*K)]
  have hkG : 4*G ≤ k := by
    dsimp [k, G, holBaseSize]
    linarith [abs_nonneg (|Λ|), abs_nonneg K, abs_nonneg (lapseBound K a |Λ|),
      abs_nonneg (geometryBound K a |Λ|), abs_nonneg (a*K)]
  have hka : |a*K| ≤ k := by
    dsimp [k, holBaseSize]
    linarith [abs_nonneg (|Λ|), abs_nonneg K, abs_nonneg (lapseBound K a |Λ|),
      abs_nonneg (geometryBound K a |Λ|), abs_nonneg (a*K)]
  have hsub : Q ⊆ D := fun p hp => (hQD hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hω := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ1 : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hω1 : ContDiffOn ℝ 1 (fun p => Real.log (Ω p)) D := hω.of_le (by norm_num)
  have hfirst {f : ℝ × ℝ → ℝ} {B : ℝ} (hf : ContDiffOn ℝ 1 f D)
      (hbound : ∀ p ∈ Q, |partialU D f p| ≤ B ∧ |partialV D f p| ≤ B) :
      derivativeSup 1 (rhoTDomain Q) (pullbackRhoT f) ≤ ENNReal.ofReal (2*B) := by
    have hh := derivativeSup_of_null_bounds hQ 1 (hf.mono hsub) (B := B) (by
      intro w p hp
      rw [word_subset hsub hQ hs.2.1 1 hf w hp]
      exact first_word_bound (hbound p hp).1 (hbound p hp).2 w)
    simpa using hh
  refine ⟨hk1, hkΛ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hK : 0 < K := (hs.2.2.2.2.2.1 p (hsub hp)).trans_le (hb.lapseUpper _ (hQD hp))
    exact (div_le_div_of_nonneg_right (hsep p hp) hK.le).trans
      (ctxPersStep0_radius_lower hdev hb (hQD hp))
  · apply (hfirst (B := |K|) hφ1 ?_).trans (ENNReal.ofReal_le_ofReal hkK)
    intro p hp
    have hh := hb.scalar p (hQD hp)
    exact ⟨by linarith [le_abs_self K, abs_nonneg (partialV D φ p)],
      by linarith [le_abs_self K, abs_nonneg (partialU D φ p)]⟩
  · apply (hfirst (B := W) hω1 ?_).trans (ENNReal.ofReal_le_ofReal hkW)
    intro p hp
    have hh := ctxPersP1_logLapse_bounds hdev hb (hQD hp)
    exact ⟨hh.2.trans (le_abs_self _), hh.1.trans (le_abs_self _)⟩
  · apply (hfirst (B := |K|) hr1 ?_).trans (ENNReal.ofReal_le_ofReal hkK)
    intro p hp
    have hh := ctxPersP1_radiusFirst_bounds hdev hb (hQD hp)
    exact ⟨hh.1.trans (le_abs_self _), hh.2.trans (le_abs_self _)⟩
  · apply (derivativeSup_of_null_bounds hQ 2 (hr2.mono hsub) (B := G) ?_).trans
      (ENNReal.ofReal_le_ofReal (by norm_num; exact hkG))
    intro w p hp
    rw [word_subset hsub hQ hs.2.1 2 hr2 w hp]
    have hh := ctxPersP1_geometry hdev hb (hQD hp)
    have hU := abs_nonneg (partialU D (fun p => Real.log (Ω p)) p)
    have hV := abs_nonneg (partialV D (fun p => Real.log (Ω p)) p)
    have hUU := abs_nonneg (partialU D (partialU D r) p)
    have hUV := abs_nonneg (partialU D (partialV D r) p)
    have hVU := abs_nonneg (partialV D (partialU D r) p)
    have hVV := abs_nonneg (partialV D (partialV D r) p)
    have hG : geometryBound K a |Λ| ≤ G := le_abs_self _
    exact second_word_bound (by linarith) (by linarith) (by linarith) (by linarith) w
  · apply ZClass.supNorm_le_ofReal
    intro p hp
    exact (ctxPersP1_radius_bound hdev hb (hQD hp)).trans ((le_abs_self _).trans hka)
  · apply ZClass.supNorm_le_ofReal
    intro p hp
    rw [abs_of_pos (Real.exp_pos _)]
    have hpos := hs.2.2.2.2.2.1 p (hsub hp)
    have hK : 0 < K := hpos.trans_le (hb.lapseUpper _ (hQD hp))
    have hKk : K ≤ k := (le_abs_self _).trans (by linarith [abs_nonneg K])
    by_cases hlog : 0 ≤ Real.log (Ω p)
    · rw [abs_of_nonneg hlog, Real.exp_log hpos]
      exact (hb.lapseUpper _ (hQD hp)).trans hKk
    · rw [abs_of_neg (lt_of_not_ge hlog), Real.exp_neg, Real.exp_log hpos]
      exact ((inv_le_comm₀ hK hpos).mp (hb.lapseLower _ (hQD hp))).trans hKk

end CriticalCollapse.CextO2
