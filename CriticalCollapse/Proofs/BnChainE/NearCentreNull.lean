module

public import CriticalCollapse.Proofs.BnChainE.NearCentreUniform
public import CriticalCollapse.Proofs.Gcc258.BncNull

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Loc4 Loc4b GtCt14 CentreExt Gcc258 SmallSet2.Unique

/-- Graph node BND-NC, ordered derivative extraction
. The bound controls every word
of the indicated order, with the source within-domain convention. -/
theorem bndNc_word_bound {D : Set (ℝ × ℝ)} {B : ℝ} :
    ∀ {n : ℕ} {f : ℝ × ℝ → ℝ}, JetDist n D f (fun _ => 0) B →
      ∀ d : Fin n → Bool, ∀ p ∈ D,
        |((List.ofFn d).foldr (fun b g => pd D b g) f) p| ≤ B
  | 0, _, h, _, p, hp => by simpa using h p hp
  | n+1, f, h, d, p, hp => by
      rw [GC3.foldr_ofFn_succ]
      exact bndNc_word_bound (h.pd_zero (d (Fin.last n))) (fun i => d i.castSucc) p hp

/-- Graph node BND-NC, radial-time to null-coordinate C2
comparison. The fixed factor four
works on every sliding triangle, including its closed edges. -/
theorem bndNc_null_jets {t₀ δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ))
    (hg : ContDiffOn ℝ 2 g (deltaJ t₀ δ))
    (hd : JetDist 2 (deltaJ t₀ δ) f g B) :
    JetDist 2 (centreTriangle t₀ (t₀+δ)) (toNullField f) (toNullField g) (4*B) := by
  let D := deltaJ t₀ δ
  let T := centreTriangle t₀ (t₀+δ)
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hdif := jetDist_sub hu hf hg hd
  have h0 := bnc0901S_null_word_bound hδ hB 0
    ((hf.sub hg).of_le (by norm_num)) (bndNc_word_bound hdif.lower.lower)
  have h1 := bnc0901S_null_word_bound hδ hB 1
    ((hf.sub hg).of_le (by norm_num)) (bndNc_word_bound hdif.lower)
  have h2 := bnc0901S_null_word_bound hδ hB 2 (hf.sub hg) (bndNc_word_bound hdif)
  apply jetDist_of_sub (uniqueDiffOn_centreTriangle (by linarith : t₀ < t₀+δ))
    (gtCt14Uniqueness_nullRegular hf) (gtCt14Uniqueness_nullRegular hg)
  apply jetBound_two
  · intro p hp
    have H := h0 (fun i => Fin.elim0 i) p hp
    simp only [List.ofFn_zero,List.foldr_nil,pow_zero,one_mul] at H
    exact H.trans (by linarith)
  · intro p hp d
    have H := h1 (fun _ => d) p hp
    simp [List.ofFn_succ] at H
    exact H.trans (by linarith)
  · intro p hp a b
    have H := h2 ![a,b] p hp
    norm_num [List.ofFn_succ] at H
    exact H

/-- Graph node BND-NC, actual source fields in null coordinates
. Pulling to radial-time coordinates
and back is the identity, so no coordinate identification premise
is needed for the three actual fields. -/
theorem bndNc_actual_null_jets {t₀ δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (centreTriangle t₀ (t₀+δ)))
    (hg : ContDiffOn ℝ 2 g (centreTriangle t₀ (t₀+δ)))
    (hd : JetDist 2 (deltaJ t₀ δ) (pullbackRhoT f) (pullbackRhoT g) B) :
    JetDist 2 (centreTriangle t₀ (t₀+δ)) f g (4*B) := by
  have hfr : ContDiffOn ℝ 2 (pullbackRhoT f) (deltaJ t₀ δ) := by
    rw [← C3Gauge.loc4Gauge_deltaJ]
    exact contDiffOn_pullbackRhoT hf
  have hgr : ContDiffOn ℝ 2 (pullbackRhoT g) (deltaJ t₀ δ) := by
    rw [← C3Gauge.loc4Gauge_deltaJ]
    exact contDiffOn_pullbackRhoT hg
  have H := bndNc_null_jets hδ hB hfr hgr hd
  have he (f : ℝ × ℝ → ℝ) : toNullField (pullbackRhoT f)=f := by
    funext p
    simp [toNullField,pullbackRhoT_apply,rhoTInv_rhoTMap]
  rwa [he,he] at H

end CriticalCollapse.BnChainE
