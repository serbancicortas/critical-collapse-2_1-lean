module

public import CriticalCollapse.Proofs.Mg155.Gauge3

@[expose] public section

namespace CriticalCollapse.BondiGauge160

open Set Filter Topology

/-- A function is `C^n` within any subset of a singleton (trivial local case). -/
lemma contDiffOn_of_subset_singleton {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} {n : WithTop ℕ∞}
    (hs : s ⊆ {x}) : ContDiffOn ℝ n f s := by
  have : ContDiffOn ℝ n f {x} := fun y hy => by
    rw [mem_singleton_iff] at hy; subst hy; exact contDiffWithinAt_singleton
  exact this.mono hs

/-- A set `I ⊆ [0,∞)` closed under passing to `[0,s]` is order connected, hence convex. -/
lemma downclosed_convex {I : Set ℝ} (hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I) : Convex ℝ I := by
  rw [convex_iff_ordConnected]
  refine ⟨fun x hx y hy z hz => ?_⟩
  exact (hI y hy).2 ⟨(hI x hx).1.trans hz.1, hz.2⟩

lemma downclosed_uniqueDiffOn {I : Set ℝ} (hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I) {t : ℝ}
    (ht : t ∈ I) (h0 : 0 < t) : UniqueDiffOn ℝ I := by
  apply uniqueDiffOn_convex (downclosed_convex hI)
  have hsub : Ioo 0 t ⊆ I := fun x hx => (hI t ht).2 ⟨hx.1.le, hx.2.le⟩
  exact ⟨t / 2, interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩⟩

/-- FTC for `x ↦ ∫₀^x h` within a down-closed set `I ⊆ [0,∞)` on which `h` is continuous. -/
theorem integral_hasDerivWithinAt {I : Set ℝ} {h : ℝ → ℝ}
    (hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I) (hc : ContinuousOn h I) {u : ℝ} (hu : u ∈ I) :
    HasDerivWithinAt (fun x => ∫ s in (0 : ℝ)..x, h s) (h u) I u := by
  have key : ∀ b ∈ I, u ≤ b → Icc 0 b ∈ 𝓝[I] u →
      HasDerivWithinAt (fun x => ∫ s in (0 : ℝ)..x, h s) (h u) I u := by
    intro b hb hub hnh
    have hsub : Icc 0 b ⊆ I := (hI b hb).2
    have hf : ContinuousOn h (Icc 0 b) := hc.mono hsub
    have hmem : u ∈ Icc 0 b := ⟨(hI u hu).1, hub⟩
    have : Fact (u ∈ Icc 0 b) := ⟨hmem⟩
    have hint : IntervalIntegrable h MeasureTheory.volume 0 u :=
      (hf.mono (Icc_subset_Icc_right hub)).intervalIntegrable_of_Icc (hI u hu).1
    have h1 := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := u)
      (s := Icc 0 b) (t := Icc 0 b) hint
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hf u hmem)
    exact h1.mono_of_mem_nhdsWithin hnh
  by_cases hex : ∃ b ∈ I, u < b
  · obtain ⟨b, hb, hub⟩ := hex
    exact key b hb hub.le (mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hub,
      fun x hx => ⟨(hI x hx.2).1, hx.1.le⟩⟩)
  · push Not at hex
    exact key u hu le_rfl (mem_nhdsWithin.2 ⟨univ, isOpen_univ, trivial,
      fun x hx => ⟨(hI x hx.2).1, hex x hx.2⟩⟩)

/-- A continuous strictly increasing map on a down-closed set `I ⊆ [0,∞)` has a continuous
set-theoretic inverse on its image (compact pieces `[0,b] ⊆ I`). -/
theorem invFunOn_continuousOn {I : Set ℝ} (hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I) {g : ℝ → ℝ}
    (hgc : ContinuousOn g I) (hmono : StrictMonoOn g I) :
    ContinuousOn (Function.invFunOn g I) (g '' I) := by
  classical
  rintro _ ⟨u0, hu0, rfl⟩
  have hinj := hmono.injOn
  have key : ∀ b ∈ I, u0 ≤ b → g '' Icc 0 b ∈ 𝓝[g '' I] (g u0) →
      ContinuousWithinAt (Function.invFunOn g I) (g '' I) (g u0) := by
    intro b hb hub hn
    have hK : Icc 0 b ⊆ I := (hI b hb).2
    have hu0K : u0 ∈ Icc 0 b := ⟨(hI u0 hu0).1, hub⟩
    have hc := Gt36P.Chart.gt36_continuousOn_invFunOn (isCompact_Icc (a := (0:ℝ)) (b := b))
      (hgc.mono hK) (hinj.mono hK)
    have h1 := hc _ ⟨u0, hu0K, rfl⟩
    have h2 : ContinuousWithinAt (Function.invFunOn g I) (g '' Icc 0 b) (g u0) := by
      refine h1.congr (fun w hw => ?_) ?_
      · obtain ⟨q, hq, rfl⟩ := hw
        rw [(hinj.mono hK).leftInvOn_invFunOn hq, hinj.leftInvOn_invFunOn (hK hq)]
      · rw [(hinj.mono hK).leftInvOn_invFunOn hu0K, hinj.leftInvOn_invFunOn hu0]
    exact h2.mono_of_mem_nhdsWithin hn
  by_cases hex : ∃ b ∈ I, u0 < b
  · obtain ⟨b, hb, hlt⟩ := hex
    refine key b hb hlt.le (mem_nhdsWithin.2 ⟨Iio (g b), isOpen_Iio, hmono hu0 hb hlt, ?_⟩)
    rintro w ⟨hw1, q, hq, rfl⟩
    refine ⟨q, ⟨(hI q hq).1, ?_⟩, rfl⟩
    by_contra hh
    have := hmono.monotoneOn hb hq (not_le.mp hh).le
    exact absurd hw1 (not_lt.mpr this)
  · push Not at hex
    refine key u0 hu0 le_rfl (mem_nhdsWithin.2 ⟨univ, isOpen_univ, trivial, ?_⟩)
    rintro w ⟨-, q, hq, rfl⟩
    exact ⟨q, ⟨(hI q hq).1, hex q hq⟩, rfl⟩

/-- The centre-normalising integral `g(x) = ∫₀^x h` of a positive `C^k` integrand on a
down-closed `I ⊆ [0,∞)`: derivative within `I`, strict monotonicity, and `C^{k+1}` of `g` and of
its set-theoretic inverse on `g '' I`. -/
theorem integral_chart {k : ℕ} {I : Set ℝ} {h g : ℝ → ℝ}
    (hg : g = fun x => ∫ s in (0 : ℝ)..x, h s)
    (hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I) (hh : ContDiffOn ℝ k h I)
    (hpos : ∀ s ∈ I, 0 < h s) :
    (∀ u ∈ I, HasDerivWithinAt g (h u) I u) ∧ StrictMonoOn g I ∧
      ContDiffOn ℝ (k + 1 : ℕ) g I ∧
      ContDiffOn ℝ (k + 1 : ℕ) (Function.invFunOn g I) (g '' I) := by
  classical
  subst hg
  set g : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, h s with hgdef
  have hcont : ContinuousOn h I := hh.continuousOn
  have hder : ∀ u ∈ I, HasDerivWithinAt g (h u) I u := fun u hu =>
    integral_hasDerivWithinAt hI hcont hu
  have hmono : StrictMonoOn g I := by
    apply strictMonoOn_of_deriv_pos (downclosed_convex hI)
    · exact fun x hx => (hder x hx).continuousWithinAt
    · intro x hx
      have hxI : x ∈ I := interior_subset hx
      have hd := (hder x hxI).hasDerivAt (mem_interior_iff_mem_nhds.1 hx)
      rw [hd.deriv]
      exact hpos x hxI
  refine ⟨hder, hmono, ?_⟩
  by_cases hnd : ∃ t ∈ I, 0 < t
  · obtain ⟨t, ht, ht0⟩ := hnd
    have hU : UniqueDiffOn ℝ I := downclosed_uniqueDiffOn hI ht ht0
    have hgsm : ContDiffOn ℝ (k + 1 : ℕ) g I := by
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hU]
      refine ⟨fun x hx => (hder x hx).differentiableWithinAt, by simp, ?_⟩
      exact hh.congr (fun x hx => (hder x hx).derivWithin (hU x hx))
    refine ⟨hgsm, ?_⟩
    have hne : ∀ x ∈ I, h x ≠ 0 := fun x hx => (hpos x hx).ne'
    let e : ℝ → ℝ ≃L[ℝ] ℝ := fun x =>
      if hx : x ∈ I then
        ContinuousLinearEquiv.equivOfInverse
          (h x • ContinuousLinearMap.id ℝ ℝ) ((h x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
          (by intro p; simp [hne x hx]) (by intro p; simp [hne x hx])
      else ContinuousLinearEquiv.refl ℝ ℝ
    have he : ∀ x ∈ I, HasFDerivWithinAt g (e x : ℝ →L[ℝ] ℝ) I x := by
      intro x hx
      have heq : (e x : ℝ →L[ℝ] ℝ) = (1 : ℝ →L[ℝ] ℝ).smulRight (h x) := by
        simp only [e, hx, dite_true]
        ext; simp
      rw [heq]
      exact (hder x hx).hasFDerivWithinAt
    have hgc : ContinuousOn (Function.invFunOn g I) (g '' I) :=
      invFunOn_continuousOn hI hgsm.continuousOn hmono
    have hsurj : SurjOn g I (g '' I) := surjOn_image g I
    exact Gt36P.Chart.gt36_inverse_contDiffOn hU hgsm e he hgc hsurj.mapsTo_invFunOn
      hsurj.rightInvOn_invFunOn
  · push Not at hnd
    have hsub : I ⊆ {0} := fun x hx => by
      have := (hI x hx).1; have := hnd x hx
      rw [mem_singleton_iff]; linarith
    refine ⟨contDiffOn_of_subset_singleton hsub, contDiffOn_of_subset_singleton (x := g 0) ?_⟩
    exact (image_mono hsub).trans (by simp)

end CriticalCollapse.BondiGauge160
