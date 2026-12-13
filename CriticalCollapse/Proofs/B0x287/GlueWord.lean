module

public import CriticalCollapse.Proofs.B0x287.S1Identities

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0

/-- Graph node B0-SOL#glue-across-C: any
coordinate word has a fixed ordered (u,V) normal form, the same on both source
sides. The two orders depend only on the word, not on the domain or field. -/
theorem glue_word_normalForm (j : ℕ) (w : Fin j → Bool) :
    ∃ a b : ℕ, a + b = j ∧
      ∀ (R : Set (ℝ × ℝ)), Reg41LocalDomain R R →
      ∀ f : ℝ × ℝ → ℝ, Reg41Smooth R f →
        EqOn (reg41Word R j w f) (mixedUV R a b f) R := by
  induction j with
  | zero => exact ⟨0,0,rfl,fun _ _ _ _ _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨a,b,hab,h⟩ := ih (Fin.tail w)
    cases hw : w 0
    · refine ⟨a,b+1,by omega,?_⟩
      intro R hd f hf
      have he := reg41Local_partial_congr hd false (h R hd f hf)
      have hsm : Reg41LocalSmooth R R (reg41Along R false b f) :=
        reg41LocalSmooth_along hd false b (fun k p hp => hf k p hp)
      have hc := reg41Local_along_partial_comm hd true false a hsm
      exact (show EqOn (reg41Word R (j+1) w f)
          (partialV R (mixedUV R a b f)) R from by
            simpa only [reg41Word,hw,reg41Partial_false] using he).trans
        (show EqOn (partialV R (mixedUV R a b f)) (mixedUV R a (b+1) f) R from hc.symm)
    · refine ⟨a+1,b,by omega,?_⟩
      intro R hd f hf
      have he := reg41Local_partial_congr hd true (h R hd f hf)
      simpa only [reg41Word,hw,mixedUV,reg41Along,reg41Partial_true] using he

/-- Graph node B0-SOL#glue-across-C: matching
ordered mixed jets through N implies matching every coordinate word through N. -/
theorem glue_wordJets_of_mixedJets {I : Set ℝ} {C : ℝ → ℝ}
    {D1 D2 : Set (ℝ × ℝ)} {f1 f2 : ℝ × ℝ → ℝ} {N : ℕ}
    (hd1 : Reg41LocalDomain D1 D1) (hd2 : Reg41LocalDomain D2 D2)
    (hf1 : Reg41Smooth D1 f1) (hf2 : Reg41Smooth D2 f2)
    (hm1 : MapsTo (fun u => (u,C u)) I D1)
    (hm2 : MapsTo (fun u => (u,C u)) I D2)
    (hmatch : ∀ a b : ℕ, a+b ≤ N →
      EqOn (fun u => mixedUV D1 a b f1 (u,C u))
        (fun u => mixedUV D2 a b f2 (u,C u)) I) :
    ∀ j ≤ N, ∀ w : Fin j → Bool,
      EqOn (fun u => reg41Word D1 j w f1 (u,C u))
        (fun u => reg41Word D2 j w f2 (u,C u)) I := by
  intro j hj w u hu
  obtain ⟨a,b,hab,h⟩ := glue_word_normalForm j w
  exact (h D1 hd1 f1 hf1 (hm1 hu)).trans
    ((hmatch a b (hab ▸ hj) hu).trans (h D2 hd2 f2 hf2 (hm2 hu)).symm)

/-- Graph node B0-SOL#glue-across-C: matching
ordered mixed jets implies equality of the actual multilinear Frechet jets.
This uses the coordinate expansion, including on the closed one-sided edges. -/
theorem glue_frechetJets_of_mixedJets {I : Set ℝ} {C : ℝ → ℝ}
    {D1 D2 : Set (ℝ × ℝ)} {f1 f2 : ℝ × ℝ → ℝ} {N : ℕ}
    (hd1 : Reg41LocalDomain D1 D1) (hd2 : Reg41LocalDomain D2 D2)
    (hf1 : Reg41Smooth D1 f1) (hf2 : Reg41Smooth D2 f2)
    (hm1 : MapsTo (fun u => (u,C u)) I D1)
    (hm2 : MapsTo (fun u => (u,C u)) I D2)
    (hmatch : ∀ a b : ℕ, a+b ≤ N →
      EqOn (fun u => mixedUV D1 a b f1 (u,C u))
        (fun u => mixedUV D2 a b f2 (u,C u)) I) :
    ∀ u ∈ I, ∀ j ≤ N,
      iteratedFDerivWithin ℝ j f1 D1 (u,C u) =
        iteratedFDerivWithin ℝ j f2 D2 (u,C u) := by
  intro u hu j hj
  have hw := glue_wordJets_of_mixedJets hd1 hd2 hf1 hf2 hm1 hm2 hmatch
  apply ContinuousMultilinearMap.ext
  intro v
  rw [reg41_multilinear_expand,reg41_multilinear_expand]
  apply Finset.sum_congr rfl
  intro w _
  rw [iteratedFDerivWithin_dir_eq_reg41Word hd1.unique (hf1 N) j hj w _ (hm1 hu),
    iteratedFDerivWithin_dir_eq_reg41Word hd2.unique (hf2 N) j hj w _ (hm2 hu)]
  exact congrArg (fun t : ℝ => (∏ i, reg41Coord (w i) (v i)) * t) (hw j hj w hu)

end CriticalCollapse.B0x287
