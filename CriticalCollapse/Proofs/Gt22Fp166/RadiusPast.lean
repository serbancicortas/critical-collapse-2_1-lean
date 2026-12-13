module

public import CriticalCollapse.Proofs.Gt22Fp166.WordClosure
public import CriticalCollapse.Proofs.GtCore148.HigherMixed

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GtMisc GGGou2 CtxHol GtCt14

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.741):
after the next scalar and lapse words are bounded, Raychaudhuri and wave-r
bound every next radius word on the original arbitrary S. The constant is
chosen from n, Lambda, r₀, lower/next field bounds and the edge norm before
all developments. There is no next-radius-jet or forcing-bound premise. -/
theorem gt22_radiusStep_uniform (n : ℕ) (Λ r₀ C A : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ B ≥ 0, ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ → n+1 ≤ k →
      RectanglePast D S u₁ u₂ v₁ v₂ →
      (∀ p ∈ S, r₀ ≤ r p) → (∀ p ∈ S, Ω p ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S,
        |wordPartial D w r p| ≤ C ∧ |wordPartial D w φ p| ≤ C ∧
        |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n+2 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
        |wordPartial D w r p| ≤ A) →
      ∀ w : List Bool, w.length ≤ n+2 → ∀ p ∈ S, |wordPartial D w r p| ≤ B := by
  obtain ⟨Bf,hBf,hforce⟩ := gt22_forcingJets_uniform n Λ r₀ C hr₀ hC
  let Br : ℝ := 2^n*C*C+2^n*C*(2^n*C*C)
  let B := C+A+Br+Bf
  have hBr : 0 ≤ Br := by dsimp [Br]; positivity
  have hCB : C ≤ B := by dsimp [B]; linarith
  have hAB : A ≤ B := by dsimp [B]; linarith
  have hrB : Br ≤ B := by dsimp [B]; linarith
  have hfB : Bf ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hnk H hr hΩ hb hedge w hw p hp
  by_cases hwlo : w.length ≤ n+1
  · exact ((hb w hwlo p hp).1).trans hCB
  have hlen : w.length=n+2 := by omega
  have hpR := (H.subset hp).1
  by_cases heU : p.1=u₁
  · exact (hedge w hw p (Or.inl ⟨heU,hpR.2⟩)).trans hAB
  by_cases heV : p.2=v₁
  · exact (hedge w hw p (Or.inr ⟨hpR.1,heV⟩)).trans hAB
  have huP : u₁ < p.1 := lt_of_le_of_ne hpR.1.1 (Ne.symm heU)
  have hvP : v₁ < p.2 := lt_of_le_of_ne hpR.2.1 (Ne.symm heV)
  let Q := Icc u₁ p.1 ×ˢ Icc v₁ p.2
  have hQS : Q ⊆ S := fun q hq => H.past p hp q
    ⟨⟨hq.1.1,hq.1.2.trans hpR.1.2⟩,⟨hq.2.1,hq.2.2.trans hpR.2.2⟩⟩ hq.1.2 hq.2.2
  have hSD : S ⊆ D := fun _ hq => (H.subset hq).2
  have hQD : Q ⊆ D := hQS.trans hSD
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc huP).prod (uniqueDiffOn_Icc hvP)
  have hs := hdev.2.2.2.2.2.1
  have hsol := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcl : Q ⊆ closure (interior Q) := by
    have hc : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
    have hi : (interior Q).Nonempty := by
      simpa only [uIcc_of_le huP.le,uIcc_of_le hvP.le] using rectangle_interior_nonempty huP.ne hvP.ne
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  have cp : ContDiffOn ℝ (n+1 : ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cr : ContDiffOn ℝ (n+1 : ℕ) r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have cw : ContDiffOn ℝ (n+1 : ℕ) (fun q => Real.log (Ω q)) D :=
    (hs.2.2.1.of_le (by exact_mod_cast hnk)).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have jr := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 (n+1) cr
    (fun v hv q hq => (hb v hv q hq).1)
  have jp := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 (n+1) cp
    (fun v hv q hq => (hb v hv q hq).2.1)
  have jw := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 (n+1) cw
    (fun v hv q hq => (hb v hv q hq).2.2)
  have bRay := gt22_rayJets_uniform n C hC hsol (cr.mono hQD) (cw.mono hQD) (cp.mono hQD) jr jw jp
  have bf := (hforce Q hQ r (fun q => Real.log (Ω q)) φ (cr.mono hQD)
    ((cw.of_le (by norm_cast; omega)).mono hQD) (cp.mono hQD) jr jw.lower jp
    (fun q hq => hr q (hQS hq))
    (fun q hq => by rw [Real.exp_log (hs.2.2.2.2.2.1 q (hQD hq))]; exact hΩ q (hQS hq))).2.2
  have bf' : JetDist n Q (radiusForcing Λ Ω r) (fun _ => 0) Bf :=
    bf.congr (fun q hq => by dsimp [radiusForcing]; rw [Real.exp_log (hs.2.2.2.2.2.1 q (hQD hq))])
      (fun _ _ => rfl)
  have hpQ : p ∈ Q := ⟨⟨huP.le,le_rfl⟩,hvP.le,le_rfl⟩
  have rreg : ContDiffOn ℝ w.length r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  rw [← gt22_words_subset hQD hQ hs.2.1 w rreg hpQ]
  have hwk : w.length ≤ k+1 := by omega
  have hpure : |((partialU Q)^[n+2] r) p| ≤ Br ∧ |((partialV Q)^[n+2] r) p| ≤ Br := by
    have bu := gt22_words_of_jetDist (List.replicate n true) bRay.1 (by simp) p hpQ
    have bv := gt22_words_of_jetDist (List.replicate n false) bRay.2 (by simp) p hpQ
    have both := And.intro bu bv
    simpa only [gt22_word_replicate,Loc4b.pd,ite_true,Bool.false_eq_true,ite_false,
      Function.iterate_succ_apply] using both
  have hc := word_counts w
  by_cases hwu : 0 < w.count true
  · by_cases hwv : 0 < w.count false
    · have eqR : EqOn (partialU Q (partialV Q r)) (radiusForcing Λ Ω r) Q := by
        intro q hq
        unfold radiusForcing
        linear_combination (hsol.2.2.2.2.2.2 q hq).2.1/2
      have he := formal_word_relation hQ hcl hsol.2.2.2.1 eqR w hwu hwv hwk hpQ
      let v := List.replicate (w.count true-1) true ++ List.replicate (w.count false-1) false
      have hvlen : v.length ≤ n := by dsimp [v]; simp only [List.length_append,List.length_replicate]; omega
      have bv := gt22_words_of_jetDist v bf' hvlen p hpQ
      have can : wordPartial Q v (radiusForcing Λ Ω r) =
          ((partialU Q)^[w.count true-1] ((partialV Q)^[w.count false-1] (radiusForcing Λ Ω r))) := by
        simp only [v,gt22_word_append,gt22_word_replicate,Loc4b.pd,ite_true,Bool.false_eq_true,ite_false]
      rw [can,← he] at bv
      exact bv.trans hfB
    · have hv0 : w.count false=0 := by omega
      have huN : w.count true=n+2 := by omega
      rw [wordPartial_eq_canonical hQ hcl w hsol.2.2.2.1 hwk hpQ,hv0,huN,Function.iterate_zero_apply]
      exact hpure.1.trans hrB
  · have hu0 : w.count true=0 := by omega
    have hvN : w.count false=n+2 := by omega
    rw [wordPartial_eq_canonical hQ hcl w hsol.2.2.2.1 hwk hpQ,hu0,hvN,Function.iterate_zero_apply]
    exact hpure.2.trans hrB

end CriticalCollapse.Gt22Fp166
