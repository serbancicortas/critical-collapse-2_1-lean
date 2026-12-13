module

public import CriticalCollapse.Proofs.RrChainC.FirstStripAnomalyTransport

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull BnChainB

/-- L2 transport up to the matching point on a closed side. The
rectangles for the commuted transport need only reach points strictly
before the matching point. Continuity supplies the final endpoint. -/
theorem rrF1Ch_lapseTransportToMatching
    {Λ u s V : ℝ} {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (H : ℝ → ℝ)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hus : u ≤ s)
    (hSegment : ∀ x ∈ Icc u s, (x,V) ∈ D)
    (hBoxes : ∀ x ∈ Ico u s, ∃ lo hi : ℝ, lo < hi ∧ V ∈ Icc lo hi ∧
      Icc u x ×ˢ Icc lo hi ⊆ D)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3) :
    let L := fun q => Real.log (Ω q)
    let Q := fun q => (Λ/2)*Ω q - partialU D φ q*partialV D φ q
    ((partialV D)^[k] L) (u,V) - iteratedDerivWithin k H J V =
      ((partialV D)^[k] L) (s,V) - iteratedDerivWithin k H J V +
        ∫ x in s..u, ((partialV D)^[k-1] Q) (x,V) := by
  intro L Q
  rcases hus.lt_or_eq with hus | rfl
  swap
  · simp
  have hD := hSol.2.1
  have hφ := hSol.2.2.2.2.1
  have hL : ContDiffOn ℝ 3 L D :=
    hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hQ : ContDiffOn ℝ 2 Q D :=
    (contDiffOn_const.mul (hSol.2.2.1.of_le (by norm_num))).sub
      ((Calc.contDiffOn_partialU hD hφ).mul (Calc.contDiffOn_partialV hD hφ))
  have hWave : EqOn (partialU D (partialV D L)) Q D := by
    intro p hp
    have hEq := (hSol.2.2.2.2.2.2 p hp).2.2.1
    dsimp only [L, Q]
    linarith only [hEq]
  let f := fun x => ((partialV D)^[k] L) (x,V)
  let g := fun x => ((partialV D)^[k-1] Q) (x,V)
  have hLf : ContDiffOn ℝ k L D := hL.of_le (by exact_mod_cast hk₃)
  have hQg : ContDiffOn ℝ (k-1 : ℕ) Q D :=
    hQ.of_le (by exact_mod_cast (show k - 1 ≤ 2 by omega))
  have hf : ContinuousOn f (Icc u s) :=
    (Calc.contDiffOn_iterate_partialV hD k 0 (by simpa using hLf)).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hSegment
  have hg : ContinuousOn g (Icc u s) :=
    (Calc.contDiffOn_iterate_partialV hD (k-1) 0 (by simpa using hQg)).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hSegment
  have hgInt : IntervalIntegrable g MeasureTheory.volume u s :=
    hg.intervalIntegrable_of_Icc hus.le
  have hPrimitive : ContinuousOn (fun x => ∫ t in u..x, g t) (Icc u s) := by
    simpa only [uIcc_of_le hus.le] using
      (intervalIntegral.continuousOn_primitive_interval' hgInt left_mem_uIcc)
  have hEq : EqOn (fun x => f x - ∫ t in u..x, g t) (fun _ => f u) (Ico u s) := by
    intro x hx
    obtain ⟨lo, hi, hlt, hV, hBox⟩ := hBoxes x hx
    exact (bncdTU_commuted_integrals hD hx.1 hlt hBox hL hQ hWave k hk₁ hk₃ V hV).symm
  have hs : s ∈ closure (Ico u s) := by
    rw [closure_Ico hus.ne]
    exact ⟨hus.le, le_rfl⟩
  have hs' : s ∈ Icc u s := ⟨hus.le, le_rfl⟩
  have hDiff := ((hf.sub hPrimitive) s hs').mono Ico_subset_Icc_self
  have hend : f s - (∫ t in u..s, g t) = f u := le_antisymm
    (ContinuousWithinAt.closure_le hs hDiff continuousWithinAt_const
      (fun x hx => (hEq hx).le))
    (ContinuousWithinAt.closure_le hs continuousWithinAt_const hDiff
      (fun x hx => (hEq hx).ge))
  change f u - _ = f s - _ + ∫ t in s..u, g t
  rw [intervalIntegral.integral_symm u s]
  linarith only [hend]

/-- The clipped strip supplies the rectangles used by L2. A rectangle
may sit above or below the ray according to which closed edge contains it. -/
theorem rrF1Ch_lapseTransportOnClippedStrip
    {Λ uIn t u s lo hi : ℝ} {curve : ℝ → ℝ} {J : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (H : ℝ → ℝ)
    (hMono : StrictMonoOn curve (Icc uIn t))
    (hs : s ∈ Icc uIn t) (hu : u ∈ Icc uIn s) (hlohi : lo < hi)
    (hV : curve s ∈ Icc lo hi)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₃ : k ≤ 3) :
    let D := {q : ℝ × ℝ | q.1 ∈ Icc uIn t ∧ curve q.1 ≤ q.2 ∧ q.2 ∈ Icc lo hi}
    let V := curve s
    let L := fun q => Real.log (Ω q)
    let Q := fun q => (Λ/2)*Ω q - partialU D φ q*partialV D φ q
    IsDoubleNullSolution 3 Λ D Ω r φ →
      ((partialV D)^[k] L) (u,V) - iteratedDerivWithin k H J V =
        ((partialV D)^[k] L) (s,V) - iteratedDerivWithin k H J V +
          ∫ x in s..u, ((partialV D)^[k-1] Q) (x,V) := by
  intro D V L Q hSol
  have hRange (x : ℝ) (hx : x ∈ Icc u s) : x ∈ Icc uIn t :=
    ⟨hu.1.trans hx.1, hx.2.trans hs.2⟩
  refine rrF1Ch_lapseTransportToMatching H hSol hu.2 ?_ ?_ hk₁ hk₃
  · intro x hx
    exact ⟨hRange x hx, hMono.monotoneOn (hRange x hx) hs hx.2, hV⟩
  · intro x hx
    have hxRange := hRange x ⟨hx.1, hx.2.le⟩
    have hBelow : curve x < V := hMono hxRange hs hx.2
    by_cases hv : lo < V
    · refine ⟨max lo (curve x), V, max_lt hv hBelow, ⟨max_le hV.1 hBelow.le, le_rfl⟩, ?_⟩
      intro p hp
      have hpRange := hRange p.1 ⟨hp.1.1, hp.1.2.trans hx.2.le⟩
      refine ⟨hpRange, ?_, ⟨(le_max_left _ _).trans hp.2.1, hp.2.2.trans hV.2⟩⟩
      exact (hMono.monotoneOn hpRange hxRange hp.1.2).trans
        ((le_max_right _ _).trans hp.2.1)
    · have hVhi : V < hi := (le_of_not_gt hv).trans_lt hlohi
      refine ⟨V, hi, hVhi, ⟨le_rfl, hVhi.le⟩, ?_⟩
      intro p hp
      have hpRange := hRange p.1 ⟨hp.1.1, hp.1.2.trans hx.2.le⟩
      exact ⟨hpRange, (hMono.monotoneOn hpRange hxRange hp.1.2).trans
        (hBelow.le.trans hp.2.1), ⟨hV.1.trans hp.2.1, hp.2.2⟩⟩

end CriticalCollapse.Cond
