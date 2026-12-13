module

public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.GtCore148.HigherForcing
public import CriticalCollapse.Proofs.GtCore148.HigherMixed
public import CriticalCollapse.Proofs.GtCore148.HigherTransport

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtCt14 GtMisc GGGou2 CtxHol

/-- Graph node GT-22#higher-order-induction:
a constant-direction word is exactly the corresponding frozen iterate. -/
theorem gt22_word_replicate (D : Set (ℝ × ℝ)) (n : ℕ) (d : Bool)
    (f : ℝ × ℝ → ℝ) :
    wordPartial D (List.replicate n d) f = ((Loc4b.pd D d)^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases d <;> simp only [List.replicate_succ,wordPartial,ih,Loc4b.pd,
      Bool.false_eq_true,ite_false,ite_true,Function.iterate_succ_apply']

/-- Graph node GT-22#higher-order-induction:
all mixed scalar/lapse words in the next order are uniformly bounded on the
original arbitrary past set S from Hj and the source edge norms. The bound
is chosen before the development and does not involve an interior next jet. -/
theorem gt22_mixedStep_uniform (n : ℕ) (Λ r₀ C : ℝ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ B ≥ 0, ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ → n+2 ≤ k →
      RectanglePast D S u₁ u₂ v₁ v₂ →
      (∀ p ∈ S, r₀ ≤ r p) → (∀ p ∈ S, Ω p ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S,
        |wordPartial D w r p| ≤ C ∧ |wordPartial D w φ p| ≤ C ∧
        |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ w : List Bool, w.length ≤ n+2 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
        |wordPartial D w φ p| ≤ A ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A) →
      ∀ w : List Bool, 0 < w.count true → 0 < w.count false → w.length ≤ n+2 →
      ∀ p ∈ S, |wordPartial D w φ p| ≤ A+B ∧
        |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A+B := by
  obtain ⟨B,hB,hforce⟩ := gt22_forcingJets_uniform n Λ r₀ C hr₀ hC
  refine ⟨B,hB,?_⟩
  intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hnk H hrad hΩ hb A hA hedge w hwu hwv hw p hp
  have hpR := (H.subset hp).1
  by_cases heU : p.1=u₁
  · have he := hedge w hw p (Or.inl ⟨heU,hpR.2⟩)
    exact ⟨he.1.trans (le_add_of_nonneg_right hB),he.2.trans (le_add_of_nonneg_right hB)⟩
  by_cases heV : p.2=v₁
  · have he := hedge w hw p (Or.inr ⟨hpR.1,heV⟩)
    exact ⟨he.1.trans (le_add_of_nonneg_right hB),he.2.trans (le_add_of_nonneg_right hB)⟩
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
    have hc : Convex ℝ Q := (convex_Icc u₁ p.1).prod (convex_Icc v₁ p.2)
    have hi : (interior Q).Nonempty := by
      simpa only [uIcc_of_le huP.le,uIcc_of_le hvP.le] using
        rectangle_interior_nonempty huP.ne hvP.ne
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  have cp : ContDiffOn ℝ (n+1 : ℕ) φ D := hs.2.2.2.2.1.of_le (by norm_cast; omega)
  have cr : ContDiffOn ℝ (n+1 : ℕ) r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have cwK : ContDiffOn ℝ k (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have cw : ContDiffOn ℝ n (fun q => Real.log (Ω q)) D := cwK.of_le (by norm_cast; omega)
  have br := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 (n+1) cr (fun v hv q hq => (hb v hv q hq).1)
  have bp := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 (n+1) cp (fun v hv q hq => (hb v hv q hq).2.1)
  have bw := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 n cw
    (fun v hv q hq => (hb v (hv.trans (Nat.le_succ n)) q hq).2.2)
  have bF := hforce Q hQ r (fun q => Real.log (Ω q)) φ (cr.mono hQD) (cw.mono hQD)
    (cp.mono hQD) br bw bp (fun q hq => hrad q (hQS hq))
    (fun q hq => by rw [Real.exp_log (hs.2.2.2.2.2.1 q (hQD hq))]; exact hΩ q (hQS hq))
  have eqΩ : EqOn (fun q => Real.exp (Real.log (Ω q))) Ω Q :=
    fun q hq => Real.exp_log (hs.2.2.2.2.2.1 q (hQD hq))
  have bwF : JetDist n Q (omegaForcing Λ Q Ω φ) (fun _ => 0) B :=
    bF.2.1.congr (fun q hq => by unfold omegaForcing; rw [eqΩ hq]) (fun _ _ => rfl)
  have heqs := ctxHol_mixed_equations (gt19_solution_two hsol) (fun q hq => hr₀.trans_le (hrad q (hQS hq)))
  let v := List.replicate (w.count true-1) true++List.replicate (w.count false-1) false
  have hvlen : v.length ≤ n := by
    have hc := word_counts w
    dsimp [v]
    simp only [List.length_append,List.length_replicate]
    omega
  have hpQ : p ∈ Q := ⟨⟨huP.le,le_rfl⟩,hvP.le,le_rfl⟩
  have bφ := gt22_words_of_jetDist v bF.1 hvlen p hpQ
  have bω := gt22_words_of_jetDist v bwF hvlen p hpQ
  have hφEq := formal_word_relation hQ hcl hsol.2.2.2.2.1 heqs.1 w hwu hwv (hw.trans hnk) hpQ
  have hωEq := formal_word_relation hQ hcl (cwK.mono hQD) heqs.2.1 w hwu hwv (hw.trans hnk) hpQ
  have can : ∀ g : ℝ × ℝ → ℝ, wordPartial Q v g =
      ((partialU Q)^[w.count true-1] ((partialV Q)^[w.count false-1] g)) := by
    intro g
    simp only [v,gt22_word_append,gt22_word_replicate,Loc4b.pd,ite_true,Bool.false_eq_true,ite_false]
  rw [can] at bφ bω
  rw [← hφEq] at bφ
  rw [← hωEq] at bω
  have cfφ : ContDiffOn ℝ w.length φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hw.trans hnk)
  have cfω : ContDiffOn ℝ w.length (fun q => Real.log (Ω q)) D := cwK.of_le (by exact_mod_cast hw.trans hnk)
  rw [gt22_words_subset hQD hQ hs.2.1 w cfφ hpQ] at bφ
  rw [gt22_words_subset hQD hQ hs.2.1 w cfω hpQ] at bω
  exact ⟨bφ.trans (le_add_of_nonneg_left hA),bω.trans (le_add_of_nonneg_left hA)⟩

end CriticalCollapse.GtCore148
