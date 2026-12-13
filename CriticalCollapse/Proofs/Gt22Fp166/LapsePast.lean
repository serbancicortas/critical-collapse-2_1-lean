module

public import CriticalCollapse.Proofs.Gt22Fp166.WordClosure
public import CriticalCollapse.Proofs.GtCore148.HigherPast

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GtMisc GGGou2 CtxHol GtCt14 DoubleNull

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.740–741):
after the next scalar jets have been obtained, every next lapse word is
bounded on the original past set. All forcing bounds are discharged from
the stated lower radius/lapse and next scalar bounds; no forcing-bound
premise remains. The constant precedes all developments and rectangles. -/
theorem gt22_lapseStep_uniform (n : ℕ) (Λ r₀ C A U V : ℝ)
    (hn : 1 ≤ n) (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ B ≥ 0, ∀ (k : ℕ) (rIn u₁ u₂ v₁ v₂ : ℝ) (φd : ℝ → ℝ)
      (D S : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ → n+1 ≤ k →
      RectanglePast D S u₁ u₂ v₁ v₂ → u₁ ≤ u₂ → v₁ ≤ v₂ →
      u₂-u₁ ≤ U → v₂-v₁ ≤ V →
      (∀ p ∈ S, r₀ ≤ r p) → (∀ p ∈ S, Ω p ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S,
        |wordPartial D w r p| ≤ C ∧ |wordPartial D w φ p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n → ∀ p ∈ S,
        |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
        |wordPartial D w φ p| ≤ A ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A) →
      ∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S,
        |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ B := by
  obtain ⟨Bm,hBm,hmix⟩ := gt22_mixedStep_uniform (n-1) Λ r₀ C hr₀ hC
  obtain ⟨Bf,hBf,hforce⟩ := gt22_forcingJets_uniform n Λ r₀ C hr₀ hC
  let B := C+A+Bm+(U+V)*Bf
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCB : C ≤ B := by dsimp [B]; nlinarith [mul_nonneg (add_nonneg hU hV) hBf]
  have hAB : A ≤ B := by dsimp [B]; nlinarith [mul_nonneg (add_nonneg hU hV) hBf]
  have hMB : A+Bm ≤ B := by dsimp [B]; nlinarith [mul_nonneg (add_nonneg hU hV) hBf]
  refine ⟨B,hB,?_⟩
  intro k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev hnk H hu hv hlenU hlenV hr hΩ brp bw hedge
  have hs := hdev.2.2.2.2.2.1
  have hSD : S ⊆ D := fun _ hp => (H.subset hp).2
  have hcl : D ⊆ closure (interior D) := fun _ hp => mem_closure_interior_of_isDevelopment hdev hp
  have cp : ContDiffOn ℝ (n+1 : ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cr : ContDiffOn ℝ (n+1 : ℕ) r D := hs.2.2.2.1.of_le (by norm_cast; omega)
  have cw : ContDiffOn ℝ (n+1 : ℕ) (fun q => Real.log (Ω q)) D :=
    (hs.2.2.1.of_le (by exact_mod_cast hnk)).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have bm : ∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
      ∀ p ∈ S, |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ A+Bm := by
    intro w hw hwu hwv p hp
    exact (hmix k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev (by omega) H hr hΩ
      (fun v hv q hq => ⟨(brp v (by omega) q hq).1,(brp v (by omega) q hq).2,
        bw v (by omega) q hq⟩) A hA
      (fun v hv => hedge v (by omega)) w hwu hwv (by omega) p hp).2
  have hEdge : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |((partialU D)^[n+1] (fun q => Real.log (Ω q))) p| ≤ A ∧
      |((partialV D)^[n+1] (fun q => Real.log (Ω q))) p| ≤ A := by
    intro p hp
    have hu' := (hedge (List.replicate (n+1) true) (by simp) p hp).2
    have hv' := (hedge (List.replicate (n+1) false) (by simp) p hp).2
    have both := And.intro hu' hv'
    simpa only [gt22_word_replicate,Loc4b.pd,ite_true,Bool.false_eq_true,ite_false] using both
  have hpure : ∀ p ∈ S,
      |((partialU D)^[n+1] (fun q => Real.log (Ω q))) p| ≤ B ∧
      |((partialV D)^[n+1] (fun q => Real.log (Ω q))) p| ≤ B := by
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
    have cnw : ContDiffOn ℝ n (fun q => Real.log (Ω q)) D := cw.of_le (by norm_cast; omega)
    have jr := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 (n+1) cr
      (fun w hw q hq => (brp w hw q hq).1)
    have jp := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 (n+1) cp
      (fun w hw q hq => (brp w hw q hq).2)
    have jw := gt22_jetDist_on_subdomain hSD hQS hQ hs.2.1 n cnw bw
    have bf := (hforce Q hQ r (fun q => Real.log (Ω q)) φ (cr.mono hQD)
      (cnw.mono hQD) (cp.mono hQD) jr jw jp (fun q hq => hr q (hQS hq))
      (fun q hq => by rw [Real.exp_log (hs.2.2.2.2.2.1 q (hQD hq))]; exact hΩ q (hQS hq))).2.1
    have bf' : JetDist n Q (omegaForcing Λ Q Ω φ) (fun _ => 0) Bf :=
      bf.congr (fun q hq => by dsimp [omegaForcing]; rw [Real.exp_log (hs.2.2.2.2.2.1 q (hQD hq))])
        (fun _ _ => rfl)
    have bPureF : ∀ q ∈ Q,
        |((partialU Q)^[n] (omegaForcing Λ Q Ω φ)) q| ≤ Bf ∧
        |((partialV Q)^[n] (omegaForcing Λ Q Ω φ)) q| ≤ Bf := by
      intro q hq
      have bu := gt22_words_of_jetDist (List.replicate n true) bf' (by simp) q hq
      have bv := gt22_words_of_jetDist (List.replicate n false) bf' (by simp) q hq
      have both := And.intro bu bv
      simpa only [gt22_word_replicate,Loc4b.pd,ite_true,Bool.false_eq_true,ite_false] using both
    have cO : ContDiffOn ℝ n Ω Q := (hs.2.2.1.of_le (by norm_cast; omega)).mono hQD
    have cG : ContDiffOn ℝ n (omegaForcing Λ Q Ω φ) Q :=
      ((Calc.contDiffOn_partialU hQ (cp.mono hQD)).mul
        (Calc.contDiffOn_partialV hQ (cp.mono hQD))).neg.add (contDiffOn_const.mul cO)
    have eqG : EqOn (partialU Q (partialV Q (fun q => Real.log (Ω q))))
        (omegaForcing Λ Q Ω φ) Q := by
      intro q hq
      unfold omegaForcing
      linear_combination (hsol.2.2.2.2.2.2 q hq).2.2.1/2
    have ef := gt22_pureIterates_subset hQD hQ hs.2.1 (n+1) cw
    have eU : ∀ u ∈ Icc u₁ p.1,
        |((partialU Q)^[n+1] (fun q => Real.log (Ω q))) (u,v₁)| ≤ A := by
      intro u hu'
      rw [ef.1 ⟨hu',le_rfl,hvP.le⟩]
      exact (hEdge (u,v₁) (Or.inr ⟨⟨hu'.1,hu'.2.trans hpR.1.2⟩,rfl⟩)).1
    have eV : ∀ v ∈ Icc v₁ p.2,
        |((partialV Q)^[n+1] (fun q => Real.log (Ω q))) (u₁,v)| ≤ A := by
      intro v hv'
      rw [ef.2 ⟨⟨le_rfl,huP.le⟩,hv'⟩]
      exact (hEdge (u₁,v) (Or.inl ⟨rfl,⟨hv'.1,hv'.2.trans hpR.2.2⟩⟩)).2
    have hpQ : p ∈ Q := ⟨⟨huP.le,le_rfl⟩,hvP.le,le_rfl⟩
    have hb := gt22_wave_pure_bounds huP hvP hn (cw.mono hQD) cG eqG hBf bPureF eU eV p hpQ
    rw [ef.1 hpQ,ef.2 hpQ] at hb
    have huLen : p.1-u₁ ≤ U := (sub_le_sub_right hpR.1.2 _).trans hlenU
    have hvLen : p.2-v₁ ≤ V := (sub_le_sub_right hpR.2.2 _).trans hlenV
    exact ⟨hb.1.trans (by dsimp [B]; nlinarith),hb.2.trans (by dsimp [B]; nlinarith)⟩
  exact gt22_words_of_lower_mixed_pure hs.2.1 hcl hSD cw
    (fun w hw p hp => (bw w hw p hp).trans hCB)
    (fun w hw hwu hwv p hp => (bm w hw hwu hwv p hp).trans hMB) hpure

end CriticalCollapse.Gt22Fp166
