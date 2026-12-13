module

public import CriticalCollapse.Proofs.Gt22Fp166.ScalarRectangleV
public import CriticalCollapse.Proofs.Gt22Fp166.WordClosure
public import CriticalCollapse.Proofs.GtCore148.HigherPast

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GtMisc GGGou2 DoubleNull

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.739–740):
the complete scalar step on the original past set S. The coefficient is
chosen from n, Lambda, r₀, the lower-jet bound, edge norm and side-length
bounds before all developments. Mixed jets are derived and both pure jets
are propagated by Volterra/Gronwall, including at the top classical order. -/
theorem gt22_scalarStep_uniform (n : ℕ) (Λ r₀ C A U V : ℝ)
    (hn : 1 ≤ n) (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ B ≥ 0, ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ → n+1 ≤ k →
      RectanglePast D S u₁ u₂ v₁ v₂ → u₁ ≤ u₂ → v₁ ≤ v₂ →
      u₂-u₁ ≤ U → v₂-v₁ ≤ V →
      (∀ p ∈ S, r₀ ≤ r p) → (∀ p ∈ S, Ω p ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S, |wordPartial D w r p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ C ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
        |wordPartial D w φ p| ≤ A ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A) →
      ∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S, |wordPartial D w φ p| ≤ B := by
  obtain ⟨Bm,hBm,hmix⟩ := gt22_mixedStep_uniform (n-1) Λ r₀ C hr₀ hC
  let C' := C+A+Bm
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hCC' : C ≤ C' := by dsimp [C']; linarith
  have hMC' : A+Bm ≤ C' := by dsimp [C']; linarith
  obtain ⟨Mu,hMu,hrectU⟩ := gt22_scalarPure_rectangle n r₀ C' hr₀ hC' hn
  obtain ⟨Mv,hMv,hrectV⟩ := gt22_scalarPure_rectangle_v n r₀ C' hr₀ hC' hn
  let Tu := (A+V*Mu)*Real.exp (Mu*V)
  let Tv := (A+U*Mv)*Real.exp (Mv*U)
  let B := C'+Tu+Tv
  have hTu : 0 ≤ Tu := by dsimp [Tu]; positivity
  have hTv : 0 ≤ Tv := by dsimp [Tv]; positivity
  have hCB : C' ≤ B := by dsimp [B]; linarith
  have hAB : A ≤ B := by dsimp [B,C']; linarith
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hnk H hu hv hlenU hlenV hr hΩ br bp hedge
  have hs := hdev.2.2.2.2.2.1
  have hSD : S ⊆ D := fun _ hp => (H.subset hp).2
  have hcl : D ⊆ closure (interior D) := fun _ hp => mem_closure_interior_of_isDevelopment hdev hp
  have cp : ContDiffOn ℝ (n+1 : ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cr : ContDiffOn ℝ (n+1 : ℕ) r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have bm : ∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
      ∀ p ∈ S, |wordPartial D w φ p| ≤ A+Bm := by
    intro w hw hwu hwv p hp
    exact (hmix k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev (by omega) H hr hΩ
      (fun v hv q hq => ⟨br v (by omega) q hq,(bp v (by omega) q hq).1,
        (bp v (by omega) q hq).2⟩) A hA
      (fun v hv => hedge v (by omega)) w hwu hwv (by omega) p hp).1
  have hEdge : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |((partialU D)^[n+1] φ) p| ≤ A ∧ |((partialV D)^[n+1] φ) p| ≤ A := by
    intro p hp
    have hu' := (hedge (List.replicate (n+1) true) (by simp) p hp).1
    have hv' := (hedge (List.replicate (n+1) false) (by simp) p hp).1
    have both := And.intro hu' hv'
    simpa only [gt22_word_replicate,Loc4b.pd,ite_true,Bool.false_eq_true,ite_false] using both
  have hpure : ∀ p ∈ S,
      |((partialU D)^[n+1] φ) p| ≤ B ∧ |((partialV D)^[n+1] φ) p| ≤ B := by
    intro p hp
    have hpR := (H.subset hp).1
    by_cases heU : p.1=u₁
    · exact ⟨(hEdge p (Or.inl ⟨heU,hpR.2⟩)).1.trans hAB,
        (hEdge p (Or.inl ⟨heU,hpR.2⟩)).2.trans hAB⟩
    by_cases heV : p.2=v₁
    · exact ⟨(hEdge p (Or.inr ⟨hpR.1,heV⟩)).1.trans hAB,
        (hEdge p (Or.inr ⟨hpR.1,heV⟩)).2.trans hAB⟩
    have huP : u₁ < p.1 := lt_of_le_of_ne hpR.1.1 (Ne.symm heU)
    have hvP : v₁ < p.2 := lt_of_le_of_ne hpR.2.1 (Ne.symm heV)
    let Q := Icc u₁ p.1 ×ˢ Icc v₁ p.2
    have hQS : Q ⊆ S := fun q hq => H.past p hp q
      ⟨⟨hq.1.1,hq.1.2.trans hpR.1.2⟩,⟨hq.2.1,hq.2.2.trans hpR.2.2⟩⟩ hq.1.2 hq.2.2
    have hQD : Q ⊆ D := hQS.trans hSD
    have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc huP).prod (uniqueDiffOn_Icc hvP)
    have hsol := Model2.isDoubleNullSolution_mono hs hQD hQ
    have ef := gt22_pureIterates_subset hQD hQ hs.2.1 (n+1) cp
    have bR : ∀ w : List Bool, w.length ≤ n+1 → ∀ q ∈ Q, |wordPartial Q w r q| ≤ C' := by
      intro w hw q hq
      rw [gt22_words_subset hQD hQ hs.2.1 w (cr.of_le (by exact_mod_cast hw)) hq]
      exact (br w hw q (hQS hq)).trans hCC'
    have bP : ∀ w : List Bool, w.length ≤ n → ∀ q ∈ Q, |wordPartial Q w φ q| ≤ C' := by
      intro w hw q hq
      rw [gt22_words_subset hQD hQ hs.2.1 w (cp.of_le (by norm_cast; omega)) hq]
      exact ((bp w hw q (hQS hq)).1).trans hCC'
    have bM : ∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
        ∀ q ∈ Q, |wordPartial Q w φ q| ≤ C' := by
      intro w hw hwu hwv q hq
      rw [gt22_words_subset hQD hQ hs.2.1 w (cp.of_le (by exact_mod_cast hw)) hq]
      exact (bm w hw hwu hwv q (hQS hq)).trans hMC'
    have eU : ∀ u ∈ Icc u₁ p.1, |((partialU Q)^[n+1] φ) (u,v₁)| ≤ A := by
      intro u hu'
      rw [ef.1 ⟨hu',le_rfl,hvP.le⟩]
      exact (hEdge (u,v₁) (Or.inr ⟨⟨hu'.1,hu'.2.trans hpR.1.2⟩,rfl⟩)).1
    have eV : ∀ v ∈ Icc v₁ p.2, |((partialV Q)^[n+1] φ) (u₁,v)| ≤ A := by
      intro v hv'
      rw [ef.2 ⟨⟨le_rfl,huP.le⟩,hv'⟩]
      exact (hEdge (u₁,v) (Or.inl ⟨rfl,⟨hv'.1,hv'.2.trans hpR.2.2⟩⟩)).2
    have hpQ : p ∈ Q := ⟨⟨huP.le,le_rfl⟩,hvP.le,le_rfl⟩
    have bU := hrectU k Λ u₁ p.1 v₁ p.2 huP hvP Ω r φ hsol hnk
      (fun q hq => hr q (hQS hq)) bR bP bM A hA eU p hpQ
    have bV := hrectV k Λ u₁ p.1 v₁ p.2 huP hvP Ω r φ hsol hnk
      (fun q hq => hr q (hQS hq)) bR bP bM A hA eV p hpQ
    rw [ef.1 hpQ] at bU
    rw [ef.2 hpQ] at bV
    have huLen : p.1-u₁ ≤ U := (sub_le_sub_right hpR.1.2 _).trans hlenU
    have hvLen : p.2-v₁ ≤ V := (sub_le_sub_right hpR.2.2 _).trans hlenV
    have bU' : |((partialU D)^[n+1] φ) p| ≤ Tu := bU.trans (by
      dsimp [Tu]; gcongr)
    have bV' : |((partialV D)^[n+1] φ) p| ≤ Tv := bV.trans (by
      dsimp [Tv]; gcongr)
    exact ⟨bU'.trans (by dsimp [B]; linarith),bV'.trans (by dsimp [B]; linarith)⟩
  exact gt22_words_of_lower_mixed_pure hs.2.1 hcl hSD cp
    (fun w hw p hp => ((bp w hw p hp).1).trans (hCC'.trans hCB))
    (fun w hw hwu hwv p hp => (bm w hw hwu hwv p hp).trans (hMC'.trans hCB)) hpure

end CriticalCollapse.Gt22Fp166
