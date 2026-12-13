module

public import CriticalCollapse.Proofs.Gcc258.BncJetContinuous
public import CriticalCollapse.Proofs.Gcc258.BncSigma

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/-- Graph node BNC09-01S(b), actual Sigma strip:
the unique local centre solutions assemble continuous radius-third,
lapse-second, and scalar-second jet fields on the closed strip. Their
restrictions are the original within-triangle jets, and each satisfies the
source time-Lipschitz estimate after chaining, including the top edge. -/
theorem bnc0901S_sigmaStrip_uniformData {Λ A2 A3 lo hi δ : ℝ}
    (hΛ : Λ < 0) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hδ : 0 < δ)
    (hwidth : δ ≤ hi-lo) (hδ14 : δ ≤ delta14' (4*(1+|Λ|+A2^2)))
    {F : ℝ → ℝ}
    (hdata : ∀ a, lo ≤ a → a+δ ≤ hi →
      ContDiffOn ℝ 3 F (Icc a (a+δ)) ∧ fC2Norm a δ F ≤ A2 ∧ fC3Norm a δ F ≤ A3) :
    let Kt := bncTimeConstant (4*(1+|Λ|+A2^2))*A3
    let R := fun d : Fin 3 → Bool => bncStripJet hi δ (fun a => (bncSigma Λ F a δ).1) d
    let W := fun d : Fin 2 → Bool => bncStripJet hi δ (fun a => (bncSigma Λ F a δ).2.1) d
    let Φ := fun d : Fin 2 → Bool => bncStripJet hi δ (fun a => (bncSigma Λ F a δ).2.2) d
    (∀ d, ContinuousOn (R d) (bncStrip lo hi δ) ∧
      (∀ a, lo ≤ a → a+δ ≤ hi → EqOn (R d)
        ((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (bncSigma Λ F a δ).1) (deltaJ a δ)) ∧
      ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (lo+ρ) (hi-ρ), ∀ t ∈ Icc (lo+ρ) (hi-ρ),
        |R d (ρ,t)-R d (ρ,s)| ≤ Kt*|t-s|) ∧
    (∀ d, ContinuousOn (W d) (bncStrip lo hi δ) ∧
      (∀ a, lo ≤ a → a+δ ≤ hi → EqOn (W d)
        ((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (bncSigma Λ F a δ).2.1) (deltaJ a δ)) ∧
      ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (lo+ρ) (hi-ρ), ∀ t ∈ Icc (lo+ρ) (hi-ρ),
        |W d (ρ,t)-W d (ρ,s)| ≤ Kt*|t-s|) ∧
    (∀ d, ContinuousOn (Φ d) (bncStrip lo hi δ) ∧
      (∀ a, lo ≤ a → a+δ ≤ hi → EqOn (Φ d)
        ((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (bncSigma Λ F a δ).2.2) (deltaJ a δ)) ∧
      ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (lo+ρ) (hi-ρ), ∀ t ∈ Icc (lo+ρ) (hi-ρ),
        |Φ d (ρ,t)-Φ d (ρ,s)| ≤ Kt*|t-s|) := by
  let M := 4*(1+|Λ|+A2^2)
  let Kt := bncTimeConstant M*A3
  let B := 2*(Kt+bncRadialConstant M*(1+A2))
  have hS (a : ℝ) (ha : lo ≤ a) (hb : a+δ ≤ hi) :=
    bnc0901S_sigma_spec hΛ hδ hδ14 (hdata a ha hb).1 (hdata a ha hb).2.1
  have hE (a : ℝ) (ha : lo ≤ a) (hb : a+δ ≤ hi) :=
    bnc0901S_uniformData hΛ hA2 hA3 hδ hδ14 (hdata a ha hb).1
      (hdata a ha hb).2.1 (hdata a ha hb).2.2 (hS a ha hb).1
  have hT (a : ℝ) (ha : lo ≤ a) (hb : a+δ ≤ hi) :=
    bnc0901S_coordinateTop hΛ hA2 hA3 hδ hδ14 (hdata a ha hb).1
      (hdata a ha hb).2.1 (hdata a ha hb).2.2 (hS a ha hb).1
  have hlo : lo+δ ≤ hi := by linarith
  have hK : 0 ≤ Kt := (hT lo le_rfl hlo).1
  have hB : 0 ≤ B := (hT lo le_rfl hlo).2.1
  have hR : ∀ a, lo ≤ a → a+δ ≤ hi →
      ContDiffOn ℝ 4 (bncSigma Λ F a δ).1 (deltaJ a δ) :=
    fun a ha hb => (hS a ha hb).2.2.2
  have hW : ∀ a, lo ≤ a → a+δ ≤ hi →
      ContDiffOn ℝ 3 (bncSigma Λ F a δ).2.1 (deltaJ a δ) :=
    fun a ha hb => (hS a ha hb).2.2.1
  have hF : ∀ a, lo ≤ a → a+δ ≤ hi →
      ContDiffOn ℝ 3 (bncSigma Λ F a δ).2.2 (deltaJ a δ) :=
    fun a ha hb => (hS a ha hb).2.1
  have hag (a b : ℝ) (ha : lo ≤ a) (hb : a+δ ≤ hi) (hc : lo ≤ b) (hd : b+δ ≤ hi)
      (s w : ℝ) (hw : 0 < w) (hsa : deltaJ s w ⊆ deltaJ a δ)
      (hsb : deltaJ s w ⊆ deltaJ b δ) :=
    bnc0901S_overlappingSolutions hδ hδ hw hsa hsb (hS a ha hb).1 (hS b hc hd).1
  have he2 (d : Fin 2 → Bool) : List.ofFn d = [d 0,d 1] := by simp [List.ofFn_succ]
  have he3 (d : Fin 3 → Bool) : List.ofFn d = [d 0,d 1,d 2] := by simp [List.ofFn_succ]
  refine ⟨?_,?_,?_⟩
  · intro d
    have hreg := hR
    have hagR := fun a b ha hb hc hd s w hw hsa hsb => (hag a b ha hb hc hd s w hw hsa hsb).1
    have H := bnc0901S_glueJet hδ hwidth hB hK hreg hagR d
      (fun a ha hb p hp => by
        simpa only [he3 d,List.foldr_cons,List.foldr_nil,pd,↓reduceIte,B,Kt,M] using
          (hT a ha hb).2.2.2.2 p hp true (d 0) (d 1) (d 2))
      (fun a ha hb ρ s t hs ht => by
        obtain ⟨_,_,_,_,L,_⟩ := hE a ha hb
        simpa only [he3 d,List.foldr_cons,List.foldr_nil] using (L ρ s t hs ht).1 (d 0) (d 1) (d 2))
    exact ⟨H.1,fun a ha hb => bnc0901S_stripJet_eq hδ hwidth
      (fun a ha hb => (hR a ha hb).of_le (by norm_num)) hagR ha hb d,H.2⟩
  · intro d
    have hagW := fun a b ha hb hc hd s w hw hsa hsb => (hag a b ha hb hc hd s w hw hsa hsb).2.1
    have H := bnc0901S_glueJet hδ hwidth hB hK hW hagW d
      (fun a ha hb p hp => by
        simpa only [he2 d,List.foldr_cons,List.foldr_nil,pd,↓reduceIte,B,Kt,M] using
          (hT a ha hb).2.2.2.1 p hp true (d 0) (d 1))
      (fun a ha hb ρ s t hs ht => by
        obtain ⟨_,_,_,_,L,_⟩ := hE a ha hb
        simpa only [he2 d,List.foldr_cons,List.foldr_nil] using (L ρ s t hs ht).2.1 (d 0) (d 1))
    exact ⟨H.1,fun a ha hb => bnc0901S_stripJet_eq hδ hwidth
      (fun a ha hb => (hW a ha hb).of_le (by norm_num)) hagW ha hb d,H.2⟩
  · intro d
    have hagF := fun a b ha hb hc hd s w hw hsa hsb => (hag a b ha hb hc hd s w hw hsa hsb).2.2
    have H := bnc0901S_glueJet hδ hwidth hB hK hF hagF d
      (fun a ha hb p hp => by
        simpa only [he2 d,List.foldr_cons,List.foldr_nil,pd,↓reduceIte,B,Kt,M] using
          (hT a ha hb).2.2.1 p hp true (d 0) (d 1))
      (fun a ha hb ρ s t hs ht => by
        obtain ⟨_,_,_,_,L,_⟩ := hE a ha hb
        simpa only [he2 d,List.foldr_cons,List.foldr_nil] using (L ρ s t hs ht).2.2 (d 0) (d 1))
    exact ⟨H.1,fun a ha hb => bnc0901S_stripJet_eq hδ hwidth
      (fun a ha hb => (hF a ha hb).of_le (by norm_num)) hagF ha hb d,H.2⟩

end CriticalCollapse.Gcc258
