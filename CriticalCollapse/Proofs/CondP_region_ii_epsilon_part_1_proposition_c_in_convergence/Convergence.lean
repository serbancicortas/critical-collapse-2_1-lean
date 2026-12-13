module

public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences
public import CriticalCollapse.Proofs.Skel.RIIE1_CIN
public import CriticalCollapse.Proofs.Skel.RR_64_D

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData

set_option autoImplicit false

private theorem firstStripIncomingRadiusMargin (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ u ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 16 : ℝ),
      ∀ (V₀ d K : ℝ) (rb rε : ℝ × ℝ → ℝ),
      let c := b0c n
      let S := RrChainC.firstStrip c Λ u ε
      let T := EpsChainB.firstStripV n c Λ u ε
      (∀ v ∈ Icc (u / 2) 0,
        d ≤ rb (u, b0Vchart n v) ∧ rb (u, b0Vchart n v) ≤ rb (u, V₀) - d) →
      (∀ V, (u, V) ∈ T → |rε (u, b0vOfV n V) - rb (u, V)| ≤ K * ε) →
      BondiConv2.fixedUSlice (Gt36.bondiMap rε '' S) u ⊆
        Icc (d - K * ε) (rb (u, V₀) - (d - K * ε)) := by
  obtain ⟨U, hU, hUone, hInterval⟩ := RiiEps.source_matching_interval_subset n hn Λ hΛ
  refine ⟨U, hU, hUone, ?_⟩
  intro u hu ε hε V₀ d K rb rε c S T hMargin hRadius
  have hCurve (w : ℝ) : vCurveEps c Λ ε w = vCurve ((1 - ε) * b0c n) Λ w := by
    simp only [c, vCurveEps, zEps, cEps, alphaEps, vCurve, zC, alphaC, neg_mul, Real.rpow_eq_pow]
  have hContain :
      Icc (vCurveEps c Λ ε u) (vCurveEps c Λ ε (uEps ε)) ⊆ Icc (u / 2) 0 := by
    simpa only [hCurve, RiiEps.sourceConeCutoff, uEps] using hInterval u hu.1 hu.2 ε hε.1 hε.2
  have hc : cEps c ε ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by linarith [hε.2] : ε < 1).ne')
      (b0Par_c_pos n hn).ne'
  have hRight := vCurveEps_neg c Λ ε (uEps ε) hΛ hc (uEps_neg hε.1)
  rw [RiiEps.fixed_u_bondi_image]
  rintro ρ ⟨v, hv, rfl⟩
  change (u, v) ∈ S at hv
  have hvneg : v < 0 := hv.2.trans_lt hRight
  have hV : (u, b0Vchart n v) ∈ T := ⟨(u, v), hv, rfl⟩
  have hPair := hRadius _ hV
  rw [b0vOfV_b0Vchart hn hvneg] at hPair
  obtain ⟨hLower, hUpper⟩ := hMargin v (hContain ⟨hv.1.2.2.1, hv.2⟩)
  obtain ⟨hDiffLower, hDiffUpper⟩ := abs_le.mp hPair
  exact ⟨by linarith only [hLower, hDiffLower], by linarith only [hUpper, hDiffUpper]⟩

/-- The target's radius margin controls the entire incoming Bondi image.
Only the radius row of the paired estimates is needed for this inclusion. -/
theorem firstStripIncomingRadiusSubset (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ u ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 16 : ℝ),
      ∀ (V₀ d K : ℝ) (rb rε : ℝ × ℝ → ℝ),
      let c := b0c n
      let S := RrChainC.firstStrip c Λ u ε
      let T := EpsChainB.firstStripV n c Λ u ε
      K * ε ≤ d →
      (∀ v ∈ Icc (u / 2) 0,
        d ≤ rb (u, b0Vchart n v) ∧ rb (u, b0Vchart n v) ≤ rb (u, V₀) - d) →
      (∀ V, (u, V) ∈ T → |rε (u, b0vOfV n V) - rb (u, V)| ≤ K * ε) →
      BondiConv2.fixedUSlice (Gt36.bondiMap rε '' S) u ⊆ Icc 0 (rb (u, V₀)) := by
  obtain ⟨U, hU, hUone, hImage⟩ := firstStripIncomingRadiusMargin n hn Λ hΛ
  refine ⟨U, hU, hUone, ?_⟩
  intro u hu ε hε V₀ d K rb rε c S T hSmall hMargin hRadius
  exact (hImage u hu ε hε V₀ d K rb rε hMargin hRadius).trans
    (Icc_subset_Icc (sub_nonneg.mpr hSmall) (sub_le_self _ (sub_nonneg.mpr hSmall)))

/-- The full-cone inverse selects an interior background label for every
first-strip incoming radius. The target's cutoff leaves at least half the
paired radius margin at both ends of the comparison interval. -/
theorem firstStripIncomingRadiusAttained (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ u ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 16 : ℝ),
      ∀ V₀ > 0, ∀ d > 0, ∀ K : ℝ, ∀ Ωb rb φb rε : ℝ × ℝ → ℝ,
      let c := b0c n
      let S := RrChainC.firstStrip c Λ u ε
      let T := EpsChainB.firstStripV n c Λ u ε
      IsDoubleNullSolution 3 Λ (b0P n u V₀) Ωb rb φb →
      HasCenterData (b0D u) (phiCenterLog c) (paperLapse n Ωb)
        (rb ∘ toUV n) (φb ∘ toUV n) →
      K * ε ≤ d / 2 →
      (∀ v ∈ Icc (u / 2) 0,
        d ≤ rb (u, b0Vchart n v) ∧ rb (u, b0Vchart n v) ≤ rb (u, V₀) - d) →
      (∀ V, (u, V) ∈ T → |rε (u, b0vOfV n V) - rb (u, V)| ≤ K * ε) →
      ∀ ρ ∈ BondiConv2.fixedUSlice (Gt36.bondiMap rε '' S) u,
        ρ ∈ Icc (d / 2) (rb (u, V₀) - d / 2) ∧
        ∃ W ∈ Ioo (b0VGamma n u) V₀, rb (u, W) = ρ ∧
          RiiEps.backgroundConeData n u V₀ rb φb ρ = φb (u, W) := by
  obtain ⟨U, hU, hUone, hImage⟩ := firstStripIncomingRadiusMargin n hn Λ hΛ
  refine ⟨U, hU, hUone, ?_⟩
  intro u hu ε hε V₀ hV₀ d hd K Ωb rb φb rε c S T hSol hCenter hSmall hMargin hRadius ρ hρ
  obtain ⟨hLower, hUpper⟩ := hImage u hu ε hε V₀ d K rb rε hMargin hRadius hρ
  have hBounds : ρ ∈ Icc (d / 2) (rb (u, V₀) - d / 2) :=
    ⟨by linarith only [hSmall, hLower], by linarith only [hSmall, hUpper]⟩
  let a := b0VGamma n u
  have ha : a < V₀ := (b0Vchart_neg hu.2).trans hV₀
  have hCenterZero : rb (u, a) = 0 :=
    (hCenter.1 (u, u) ⟨le_rfl, le_rfl, hu.2⟩).2.mpr rfl
  have hContinuous : ContinuousOn (fun W => rb (u, W)) (Icc a V₀) :=
    hSol.2.2.2.1.continuousOn.comp (by fun_prop) (fun _ hW => ⟨le_rfl, hu.2, hW.1, hW.2⟩)
  have hLeft : rb (u, a) < ρ := by rw [hCenterZero]; linarith only [hd, hBounds.1]
  have hRight : ρ < rb (u, V₀) := by linarith only [hd, hBounds.2]
  obtain ⟨w, hw, hEq⟩ := intermediate_value_Icc ha.le hContinuous ⟨hLeft.le, hRight.le⟩
  let F := fun W => 2 * rb (u, W)
  let W := Function.invFunOn F (Icc a V₀) (2 * ρ)
  have hW : W ∈ Icc a V₀ ∧ F W = 2 * ρ :=
    Function.invFunOn_pos ⟨w, hw, congrArg (2 * ·) hEq⟩
  have hRadiusEq : rb (u, W) = ρ := by linarith only [hW.2]
  refine ⟨hBounds, W, ⟨lt_of_le_of_ne hW.1.1 ?_, lt_of_le_of_ne hW.1.2 ?_⟩, hRadiusEq, rfl⟩
  · intro he
    change a = W at he
    exact hLeft.ne (by rw [he]; exact hRadiusEq)
  · intro he
    exact hRight.ne (by rw [← he]; exact hRadiusEq.symm)

private theorem outgoingTrace_deriv {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    {u : ℝ} {I : Set ℝ} {v : ℝ} (hv : v ∈ I)
    (hMap : MapsTo (fun t : ℝ => (u, t)) I D) (hF : DifferentiableOn ℝ F D) :
    HasDerivWithinAt (fun t => F (u, t)) (partialV D F (u, v)) I v :=
  (hF _ (hMap hv)).hasFDerivWithinAt.comp_hasDerivWithinAt v
    ((hasDerivWithinAt_const v I u).prodMk (hasDerivWithinAt_id v I)) hMap

private theorem normalizedRadiusSlope_antitone {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u a b : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hMap : MapsTo (fun t : ℝ => (u, t)) (Icc a b) D)
    (hNonneg : ∀ t ∈ Icc a b, 0 ≤ r (u, t)) :
    AntitoneOn (fun t => (Ω (u, t))⁻¹ * partialV D r (u, t)) (Icc a b) := by
  let F := fun p => (Ω p)⁻¹ * partialV D r p
  have hΩ (t : ℝ) (ht : t ∈ Icc a b) : 0 < Ω (u, t) :=
    hSol.2.2.2.2.2.1 _ (hMap ht)
  have hF : ContDiffOn ℝ 1 F D :=
    ((hSol.2.2.1.of_le (by norm_num)).inv (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')).mul
      (Calc.contDiffOn_partialV hSol.2.1 (hSol.2.2.2.1.of_le (by norm_num)))
  have hGDeriv (t : ℝ) (ht : t ∈ Icc a b) :=
    outgoingTrace_deriv ht hMap (hF.differentiableOn one_ne_zero)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hGDeriv t ht).continuousWithinAt)
    (fun t ht => (hGDeriv t (interior_subset ht)).mono interior_subset) ?_
  intro t ht
  have ht' := interior_subset ht
  change partialV D F (u, t) ≤ 0
  rw [(hSol.2.2.2.2.2.2 _ (hMap ht')).2.2.2.2]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hΩ _ ht').le)
    (hNonneg _ ht')) (sq_nonneg _))

private theorem radiusFiber_unique_of_nonnegative {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u a b x y : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hMap : MapsTo (fun t : ℝ => (u, t)) (Icc a b) D)
    (hNonneg : ∀ t ∈ Icc a b, 0 ≤ r (u, t))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxSlope : 0 < partialV D r (u, x)) (hxRadius : r (u, x) < r (u, b))
    (hEqual : r (u, y) = r (u, x)) : y = x := by
  let g := fun t => (Ω (u, t))⁻¹ * partialV D r (u, t)
  have hΩ (t : ℝ) (ht : t ∈ Icc a b) : 0 < Ω (u, t) :=
    hSol.2.2.2.2.2.1 _ (hMap ht)
  have hAntitone : AntitoneOn g (Icc a b) :=
    normalizedRadiusSlope_antitone hSol hMap hNonneg
  have hRDeriv {s t w : ℝ} (hSub : Icc s t ⊆ Icc a b) (hw : w ∈ Icc s t) :=
    outgoingTrace_deriv hw (hMap.mono_left hSub) (hSol.2.2.2.1.differentiableOn (by norm_num))
  have hRolle {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      (hst : s < t) (heq : r (u, s) = r (u, t)) : ∃ w ∈ Ioo s t, g w = 0 := by
    have hSub := Icc_subset_Icc hs.1 ht.2
    obtain ⟨w, hw, hzero⟩ := exists_hasDerivAt_eq_zero hst
      (fun w hw => (hRDeriv hSub hw).continuousWithinAt) heq
      (fun w hw => (hRDeriv hSub (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2))
    exact ⟨w, hw, by simp only [g, hzero, mul_zero]⟩
  rcases lt_trichotomy y x with hyx | he | hxy
  · obtain ⟨w, hw, hzero⟩ := hRolle hy hx hyx hEqual
    have hw' : w ∈ Icc a b := ⟨hy.1.trans hw.1.le, hw.2.le.trans hx.2⟩
    have hpos : 0 < g x := mul_pos (inv_pos.mpr (hΩ _ hx)) hxSlope
    exact False.elim (hpos.not_ge (hzero ▸ hAntitone hw' hx hw.2.le))
  · exact he
  · obtain ⟨w, hw, hzero⟩ := hRolle hx hy hxy hEqual.symm
    have hw' : w ∈ Icc a b := ⟨hx.1.trans hw.1.le, hw.2.le.trans hy.2⟩
    have hSub := Icc_subset_Icc hy.1 (le_refl b)
    have hDecreasing : AntitoneOn (fun t => r (u, t)) (Icc y b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y b)
        (fun t ht => (hRDeriv hSub ht).continuousWithinAt)
        (fun t ht => (hRDeriv hSub (interior_subset ht)).mono interior_subset) ?_
      intro t ht
      have ht' : t ∈ Icc y b := interior_subset ht
      have hg : g t ≤ 0 := hzero ▸ hAntitone hw' (hSub ht') (hw.2.le.trans ht'.1)
      exact nonpos_of_mul_nonpos_right hg (inv_pos.mpr (hΩ _ (hSub ht')))
    exact False.elim (hxRadius.not_ge
      ((hDecreasing ⟨le_rfl, hy.2⟩ ⟨hy.2, le_rfl⟩ hy.2).trans_eq hEqual))

private theorem fullConePullback_collision {n : ℕ} (hn : 4 ≤ n)
    {uIn V₀ v : ℝ} (huIn : uIn < 0) (hV₀ : 0 < V₀)
    {rb φb : ℝ × ℝ → ℝ} (hv : v ∈ Ico (uIn / 2) 0)
    (hMismatch : RiiEps.backgroundConeData n uIn V₀ rb φb
      (rb (uIn, b0Vchart n v)) ≠ φb (uIn, b0Vchart n v)) :
    ∃ W ∈ Icc (b0VGamma n uIn) V₀,
      rb (uIn, W) = rb (uIn, b0Vchart n v) ∧
      φb (uIn, W) ≠ φb (uIn, b0Vchart n v) := by
  have hvCone : b0Vchart n v ∈ Icc (b0VGamma n uIn) V₀ :=
    ⟨(b0Vchart_le_iff (by omega) huIn hv.2).2 (by linarith [hv.1]),
      (b0Vchart_neg hv.2).le.trans hV₀.le⟩
  let F := fun W : ℝ => 2 * rb (uIn, W)
  let W := Function.invFunOn F (Icc (b0VGamma n uIn) V₀) (F (b0Vchart n v))
  have hW : W ∈ Icc (b0VGamma n uIn) V₀ ∧ F W = F (b0Vchart n v) :=
    Function.invFunOn_pos ⟨b0Vchart n v, hvCone, rfl⟩
  exact ⟨W, hW.1, by linarith only [hW.2], hMismatch⟩

/-- A wrong scalar value from the full-cone inverse forces negative
background radius at an interior exterior label on the same cone. -/
theorem firstStripPullback_or_negativeExterior {n : ℕ} (hn : 4 ≤ n)
    {Λ u V₀ d : ℝ} (hu : u < 0) (hV₀ : 0 < V₀) (hd : 0 < d)
    {Ω rb φb : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω rb φb)
    (hCenter : HasCenterData (b0D u) (phiCenterLog (b0c n)) (paperLapse n Ω)
      (rb ∘ toUV n) (φb ∘ toUV n))
    (hMargin : ∀ v ∈ Icc (u / 2) 0,
      d ≤ rb (u, b0Vchart n v) ∧ rb (u, b0Vchart n v) ≤ rb (u, V₀) - d)
    {v : ℝ} (hv : v ∈ Ico (u / 2) 0)
    (hSlope : 0 < partialV (b0P n u V₀) rb (u, b0Vchart n v)) :
    RiiEps.backgroundConeData n u V₀ rb φb (rb (u, b0Vchart n v)) = φb (u, b0Vchart n v) ∨
      ∃ w ∈ Ioo 0 V₀, rb (u, w) < 0 := by
  by_cases hNeg : ∃ w ∈ Ioo 0 V₀, rb (u, w) < 0
  · exact Or.inr hNeg
  left
  by_contra hMismatch
  obtain ⟨w, hw, hEqual, hScalar⟩ := fullConePullback_collision hn hu hV₀ hv hMismatch
  have hn' : 1 ≤ n := by omega
  have hChartZero : b0Vchart n 0 = 0 := by
    unfold b0Vchart
    rw [abs_zero, Real.zero_rpow (chartExp_pos hn').ne', neg_zero]
  obtain ⟨hAtZero, hAtEnd⟩ := hMargin 0 ⟨by linarith, le_rfl⟩
  rw [hChartZero] at hAtZero hAtEnd
  have hConeNonneg (t : ℝ) (ht : t ∈ Icc (b0VGamma n u) V₀) : 0 ≤ rb (u, t) := by
    rcases lt_trichotomy t 0 with htNeg | rfl | htPos
    · have hLabel : u ≤ b0vOfV n t := by
        rw [← RiiEps.background_inverse_chart_center hn' hu]
        exact (RiiEps.background_inverse_chart_strictMono hn').monotoneOn
          (b0Vchart_neg hu).le htNeg.le ht.1
      have h := (hCenter.1 (u, b0vOfV n t) ⟨le_rfl, hLabel, b0vOfV_neg htNeg⟩).1
      simpa only [Function.comp_apply, toUV, b0Vchart_b0vOfV hn' htNeg] using h
    · exact hd.le.trans hAtZero
    · rcases lt_or_eq_of_le ht.2 with htInt | rfl
      · exact le_of_not_gt (fun h => hNeg ⟨t, ⟨htPos, htInt⟩, h⟩)
      · linarith only [hd, hAtZero, hAtEnd]
  have hPaired : b0Vchart n v ∈ Icc (b0VGamma n u) V₀ :=
    ⟨(b0Vchart_le_iff hn' hu hv.2).2 (by linarith [hv.1]),
      (b0Vchart_neg hv.2).le.trans hV₀.le⟩
  have hEnd := (hMargin v ⟨hv.1, hv.2.le⟩).2.trans_lt (sub_lt_self _ hd)
  have hwEq := radiusFiber_unique_of_nonnegative hSol
    (fun _ ht => ⟨le_rfl, hu, ht.1, ht.2⟩)
    hConeNonneg hPaired hw hSlope hEnd hEqual
  exact hScalar (by rw [hwEq])

/-- If the exterior radius dips below zero and recovers above its seam value,
every radius through the seam value has a descending and an ascending exterior
preimage on opposite sides of the dip. -/
theorem firstStripExteriorRadiusCrossings {n : ℕ} {Λ u V₀ z : ℝ}
    (hu : u < 0) (hz : z ∈ Ioo 0 V₀) {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ)
    (hSlope : 0 < partialV (b0P n u V₀) r (u, 0))
    (hDip : r (u, z) < 0) (hEnd : r (u, 0) < r (u, V₀)) :
    ∀ ρ ∈ Icc 0 (r (u, 0)),
      (∃ x ∈ Ioo 0 z, r (u, x) = ρ ∧ partialV (b0P n u V₀) r (u, x) < 0) ∧
      ∃ y ∈ Ioo z V₀, r (u, y) = ρ ∧ 0 < partialV (b0P n u V₀) r (u, y) := by
  let D := b0P n u V₀
  let R := fun t => r (u, t)
  let slope := fun t => partialV D r (u, t)
  have hMap {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ V₀) :
      MapsTo (fun t : ℝ => (u, t)) (Icc a b) D := fun _ ht =>
    ⟨le_rfl, hu, (b0Vchart_neg hu).le.trans (ha.trans ht.1), ht.2.trans hb⟩
  have hDeriv {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ V₀) {t : ℝ} (ht : t ∈ Icc a b) :
      HasDerivWithinAt R (slope t) (Icc a b) t :=
    outgoingTrace_deriv ht (hMap ha hb) (hSol.2.2.2.1.differentiableOn (by norm_num))
  have hBump : ∃ w ∈ Icc 0 z, R 0 < R w := by
    by_contra! h
    have hMax : IsMaxOn R (Icc 0 z) 0 := h
    have hTangent : z ∈ posTangentConeAt (Icc (0 : ℝ) z) 0 := by
      simpa only [sub_zero] using (sub_mem_posTangentConeAt_of_segment_subset
        (segment_eq_Icc hz.1.le ▸ Subset.rfl : segment ℝ (0 : ℝ) z ⊆ Icc 0 z))
    have hNonpos : slope 0 * z ≤ 0 := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
        using hMax.isLocalMaxOn.hasFDerivWithinAt_nonpos
          (hDeriv le_rfl hz.2.le (left_mem_Icc.mpr hz.1.le)).hasFDerivWithinAt hTangent
    exact (mul_pos hSlope hz.1).not_ge hNonpos
  obtain ⟨w, hw, hBump⟩ := hBump
  intro ρ hρ
  have hzρ : R z < ρ := hDip.trans_le hρ.1
  have hρw : ρ < R w := hρ.2.trans_lt hBump
  have hρEnd : ρ < R V₀ := hρ.2.trans_lt hEnd
  have hCont : ContinuousOn R (Icc w V₀) :=
    fun _ ht => (hDeriv hw.1 le_rfl ht).continuousWithinAt
  let levels := Icc w V₀ ∩ R ⁻¹' Iic ρ
  have hCompact : IsCompact levels := isCompact_Icc.of_isClosed_subset
    (hCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hNonempty : levels.Nonempty := ⟨z, ⟨hw.2, hz.2.le⟩, hzρ.le⟩
  obtain ⟨x, ⟨hx, hxR⟩, hxMin⟩ := hCompact.exists_isMinOn hNonempty continuousOn_id
  obtain ⟨y, ⟨hy, hyR⟩, hyMax⟩ := hCompact.exists_isMaxOn hNonempty continuousOn_id
  have hwx : w < x := lt_of_le_of_ne hx.1 (fun e => hρw.not_ge (e ▸ hxR))
  have hyb : y < V₀ := lt_of_le_of_ne hy.2 (fun e => hρEnd.not_ge (e ▸ hyR))
  have hLeftSub := Icc_subset_Icc (le_refl w) hx.2
  have hRightSub := Icc_subset_Icc hy.1 (le_refl V₀)
  have hxEq : R x = ρ := by
    obtain ⟨s, hs, hEq⟩ := intermediate_value_Icc' hx.1 (hCont.mono hLeftSub)
      (show ρ ∈ Icc (R x) (R w) from ⟨hxR, hρw.le⟩)
    have hxs : x ≤ s := hxMin ⟨hLeftSub hs, hEq.le⟩
    rwa [le_antisymm hs.2 hxs] at hEq
  have hyEq : R y = ρ := by
    obtain ⟨s, hs, hEq⟩ := intermediate_value_Icc hy.2 (hCont.mono hRightSub)
      (show ρ ∈ Icc (R y) (R V₀) from ⟨hyR, hρEnd.le⟩)
    have hsy : s ≤ y := hyMax ⟨hRightSub hs, hEq.le⟩
    rwa [le_antisymm hsy hs.1] at hEq
  have hxz : x < z :=
    lt_of_le_of_ne (hxMin ⟨⟨hw.2, hz.2.le⟩, hzρ.le⟩) (fun e => hzρ.ne (e ▸ hxEq))
  have hzy : z < y :=
    lt_of_le_of_ne (hyMax ⟨⟨hw.2, hz.2.le⟩, hzρ.le⟩) (fun e => hzρ.ne (e.symm ▸ hyEq))
  have hNonnegLeft (t : ℝ) (ht : t ∈ Icc w x) : 0 ≤ R t := by
    rcases ht.2.lt_or_eq with htx | rfl
    · exact hρ.1.trans (le_of_not_ge (fun h => htx.not_ge (hxMin ⟨hLeftSub ht, h⟩)))
    · exact hxEq.symm ▸ hρ.1
  have hNonnegRight (t : ℝ) (ht : t ∈ Icc y V₀) : 0 ≤ R t := by
    rcases ht.1.lt_or_eq with hyt | hyt
    · exact hρ.1.trans (le_of_not_ge (fun h => hyt.not_ge (hyMax ⟨hRightSub ht, h⟩)))
    · exact hyt ▸ hyEq.symm ▸ hρ.1
  have hAntiLeft := normalizedRadiusSlope_antitone hSol (hMap hw.1 hx.2) hNonnegLeft
  have hAntiRight := normalizedRadiusSlope_antitone hSol (hMap (hw.1.trans hy.1) le_rfl)
    hNonnegRight
  obtain ⟨s, hs, hsSlope⟩ := exists_hasDerivAt_eq_slope R slope hwx (hCont.mono hLeftSub)
    (fun t ht => (hDeriv hw.1 hx.2 (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  obtain ⟨t, ht, htSlope⟩ := exists_hasDerivAt_eq_slope R slope hyb (hCont.mono hRightSub)
    (fun t ht => (hDeriv (hw.1.trans hy.1) le_rfl (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
  rw [hxEq] at hsSlope
  rw [hyEq] at htSlope
  have hNeg : slope s < 0 := hsSlope ▸ div_neg_of_neg_of_pos (sub_neg.mpr hρw) (sub_pos.mpr hwx)
  have hPos : 0 < slope t := htSlope ▸ div_pos (sub_pos.mpr hρEnd) (sub_pos.mpr hyb)
  have hΩ (q : ℝ) (hq : q ∈ Icc w V₀) := hSol.2.2.2.2.2.1 _ (hMap hw.1 le_rfl hq)
  have hNegX := (hAntiLeft (Ioo_subset_Icc_self hs) ⟨hwx.le, le_rfl⟩ hs.2.le).trans_lt
    (mul_neg_of_pos_of_neg (inv_pos.mpr (hΩ s (hLeftSub (Ioo_subset_Icc_self hs)))) hNeg)
  have hPosY := (mul_pos (inv_pos.mpr (hΩ t (hRightSub (Ioo_subset_Icc_self ht)))) hPos).trans_le
    (hAntiRight ⟨le_rfl, hyb.le⟩ (Ioo_subset_Icc_self ht) ht.1.le)
  exact ⟨⟨x, ⟨hw.1.trans_lt hwx, hxz⟩, hxEq,
      neg_of_mul_neg_right hNegX (inv_pos.mpr (hΩ x hx)).le⟩,
    y, ⟨hzy, hyb⟩, hyEq, pos_of_mul_pos_right hPosY (inv_pos.mpr (hΩ y hy)).le⟩

set_option linter.unusedVariables false in
/-- Apply the CIN estimate using the supplied background pullback identity. The smaller
cutoffs enforce the first-strip parameter and radius margin bounds. The estimate applies
on the full resulting epsilon range, including when the incoming cone meets the seam
at its first-strip endpoint. -/
theorem P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel
    (h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :
      Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences)
    (h_RIIE1_CIN : Skel.RIIE1_CIN) (h_RR_64_D : Skel.RR_64_D) :
    Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀, hη₀, hηcap, hCIN⟩ := h_RIIE1_CIN n hn Λ hΛ
  refine ⟨η₀, hη₀, hηcap, ?_⟩
  intro η hη θ Cr hCr Cφ hCφ C₀ hC₀ CBD hCBD
  obtain ⟨U, hU, hUone, E, hE, _, hCIN⟩ := hCIN η hη Cr hCr Cφ hCφ C₀ hC₀ CBD hCBD
  have hnpos : 0 < n := by omega
  have hθ : 0 < θ := by
    dsimp [θ]
    exact div_pos hη.1 (by positivity)
  let E' := min E (1 / (200 * (n : ℝ)^2))
  have hE' : 0 < E' := lt_min hE (by positivity)
  refine ⟨U, hU, hUone, E', hE', min_le_right _ _, ?_⟩
  intro uIn huIn Cbg hCbg d hd
  obtain ⟨εCIN, hεCIN, hεcap, C, hC, hEstimate⟩ := hCIN uIn huIn Cbg hCbg d hd
  have huAbs : 0 < |uIn| := abs_pos.mpr (ne_of_lt huIn.2)
  let εmargin := d / (2 * Cr * θ⁻¹ * |uIn|^(c^2 + 2 - θ))
  have hεmargin : 0 < εmargin := by
    dsimp [εmargin]
    positivity
  let εbound := min (min E' (eps1 uIn)) εmargin
  have heps1 : 0 < eps1 uIn := hεCIN.trans_le (hεcap.trans (min_le_right _ _))
  have hεbound : 0 < εbound := lt_min (lt_min hE' heps1) hεmargin
  refine ⟨min εCIN εbound, lt_min hεCIN hεbound, min_le_right _ _, C, hC, ?_⟩
  intro V₀ hV₀ Ωb rb φb P₀ DB r φ hsol hcenter J f r₀ hf hfj _ hmargin hbg hPull ε hε
  have hε' : ε ∈ Ioo 0 εCIN := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  exact hEstimate V₀ hV₀ Ωb rb φb hsol hcenter hf hfj hmargin hbg hPull ε hε'

/-- The earlier pullback-obstruction statement follows from the corrected convergence theorem. -/
theorem P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel_or_pullback_failure
    (h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :
      Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences)
    (h_RIIE1_CIN : Skel.RIIE1_CIN) (h_RR_64_D : Skel.RR_64_D) :
    Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence ∨
      ∃ (n : ℕ) (Λ uIn V₀ Cbg d : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
        let P₀ := b0P n uIn V₀
        let J := Icc 0 (rb (uIn, V₀))
        let f := RiiEps.backgroundConeData n uIn V₀ rb φb
        let r₀ := rb (uIn, 0)
        4 ≤ n ∧ Λ < 0 ∧ uIn < 0 ∧ 0 < V₀ ∧ 0 < Cbg ∧ 0 < d ∧
        IsDoubleNullSolution 3 Λ P₀ Ωb rb φb ∧
        HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb)
          (rb ∘ toUV n) (φb ∘ toUV n) ∧
        ContDiffOn ℝ 3 f J ∧
        (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ Cbg) ∧
        (∀ i : ℕ, i ≤ 3 →
          iteratedDerivWithin i f (Icc 0 r₀) r₀ = iteratedDerivWithin i f J r₀ ∧
          iteratedDerivWithin i f (Icc r₀ (rb (uIn, V₀))) r₀ =
            iteratedDerivWithin i f J r₀) ∧
        (∀ v ∈ Icc (uIn / 2) 0,
          let V := b0Vchart n v
          d ≤ rb (uIn, V) ∧ rb (uIn, V) ≤ rb (uIn, V₀) - d) ∧
        (∀ v ∈ Icc (uIn / 2) 0,
          let p := (uIn, b0Vchart n v)
          0 < partialV P₀ rb p ∧ |partialV P₀ φb p| ≤ Cbg) ∧
        ∃ v ∈ Ico (uIn / 2) 0,
          f (rb (uIn, b0Vchart n v)) ≠ φb (uIn, b0Vchart n v) ∧
          ∃ W ∈ Icc (b0VGamma n uIn) V₀,
            rb (uIn, W) = rb (uIn, b0Vchart n v) ∧
            φb (uIn, W) ≠ φb (uIn, b0Vchart n v) := by
  exact Or.inl (P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel
    h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences h_RIIE1_CIN h_RR_64_D)

/-- Under the fixed predecessor interfaces, failure of the target forces an
admissible background with negative radius beyond the seam (V = 0). -/
theorem P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel_or_negativeExterior
    (h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :
      Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences)
    (h_RIIE1_CIN : Skel.RIIE1_CIN) (h_RR_64_D : Skel.RR_64_D) :
    Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence ∨
      ∃ (n : ℕ) (Λ u V₀ Cbg d : ℝ) (Ω rb φb : ℝ × ℝ → ℝ),
        let D := b0P n u V₀
        let J := Icc 0 (rb (u, V₀))
        let f := RiiEps.backgroundConeData n u V₀ rb φb
        let r₀ := rb (u, 0)
        4 ≤ n ∧ Λ < 0 ∧ u < 0 ∧ 0 < V₀ ∧ 0 < Cbg ∧ 0 < d ∧
        IsDoubleNullSolution 3 Λ D Ω rb φb ∧
        HasCenterData (b0D u) (phiCenterLog (b0c n)) (paperLapse n Ω)
          (rb ∘ toUV n) (φb ∘ toUV n) ∧
        ContDiffOn ℝ 3 f J ∧
        (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ Cbg) ∧
        (∀ i : ℕ, i ≤ 3 →
          iteratedDerivWithin i f (Icc 0 r₀) r₀ = iteratedDerivWithin i f J r₀ ∧
          iteratedDerivWithin i f (Icc r₀ (rb (u, V₀))) r₀ =
            iteratedDerivWithin i f J r₀) ∧
        (∀ v ∈ Icc (u / 2) 0, d ≤ rb (u, b0Vchart n v) ∧
          rb (u, b0Vchart n v) ≤ rb (u, V₀) - d) ∧
        (∀ v ∈ Icc (u / 2) 0,
          let p := (u, b0Vchart n v)
          0 < partialV D rb p ∧ |partialV D φb p| ≤ Cbg) ∧
        (∃ v ∈ Ico (u / 2) 0, f (rb (u, b0Vchart n v)) ≠ φb (u, b0Vchart n v)) ∧
        ∃ w ∈ Ioo 0 V₀, rb (u, w) < 0 := by
  refine (P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel_or_pullback_failure
    h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences h_RIIE1_CIN h_RR_64_D).imp_right ?_
  rintro ⟨n, Λ, u, V₀, Cbg, d, Ω, rb, φb, hn, hΛ, hu, hV₀, hCbg, hd, hSol,
    hCenter, hf, hBounds, hJets, hMargin, hBg, v, hv, hMismatch, _⟩
  exact ⟨n, Λ, u, V₀, Cbg, d, Ω, rb, φb, hn, hΛ, hu, hV₀, hCbg, hd, hSol,
    hCenter, hf, hBounds, hJets, hMargin, hBg, ⟨v, hv, hMismatch⟩,
    (firstStripPullback_or_negativeExterior hn hu hV₀ hd hSol hCenter hMargin hv
      (hBg v ⟨hv.1, hv.2.le⟩).1).resolve_left hMismatch⟩

/-- A failure of the convergence claim requires a pullback mismatch and
two regular exterior preimages at each radius up to the seam, on the same
solution and on opposite sides of one negative-radius point. -/
theorem P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel_or_exteriorCrossings
    (h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :
      Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences)
    (h_RIIE1_CIN : Skel.RIIE1_CIN) (h_RR_64_D : Skel.RR_64_D) :
    Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence ∨
      ∃ (n : ℕ) (Λ u V₀ Cbg d : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
        let D := b0P n u V₀
        let J := Icc 0 (r (u, V₀))
        let f := RiiEps.backgroundConeData n u V₀ r φ
        let r₀ := r (u, 0)
        4 ≤ n ∧ Λ < 0 ∧ u < 0 ∧ 0 < V₀ ∧ 0 < Cbg ∧ 0 < d ∧
        IsDoubleNullSolution 3 Λ D Ω r φ ∧
        HasCenterData (b0D u) (phiCenterLog (b0c n)) (paperLapse n Ω)
          (r ∘ toUV n) (φ ∘ toUV n) ∧
        ContDiffOn ℝ 3 f J ∧
        (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ Cbg) ∧
        (∀ i : ℕ, i ≤ 3 →
          iteratedDerivWithin i f (Icc 0 r₀) r₀ = iteratedDerivWithin i f J r₀ ∧
          iteratedDerivWithin i f (Icc r₀ (r (u, V₀))) r₀ =
            iteratedDerivWithin i f J r₀) ∧
        (∀ v ∈ Icc (u / 2) 0,
          d ≤ r (u, b0Vchart n v) ∧ r (u, b0Vchart n v) ≤ r (u, V₀) - d) ∧
        (∀ v ∈ Icc (u / 2) 0,
          let p := (u, b0Vchart n v)
          0 < partialV D r p ∧ |partialV D φ p| ≤ Cbg) ∧
        (∃ v ∈ Ico (u / 2) 0, f (r (u, b0Vchart n v)) ≠ φ (u, b0Vchart n v)) ∧
        ∃ z ∈ Ioo 0 V₀, r (u, z) < 0 ∧ ∀ ρ ∈ Icc 0 r₀,
          (∃ x ∈ Ioo 0 z, r (u, x) = ρ ∧ partialV D r (u, x) < 0) ∧
          ∃ y ∈ Ioo z V₀, r (u, y) = ρ ∧ 0 < partialV D r (u, y) := by
  refine (P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel_or_negativeExterior
    h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences h_RIIE1_CIN h_RR_64_D).imp_right ?_
  rintro ⟨n, Λ, u, V₀, Cbg, d, Ω, r, φ, hn, hΛ, hu, hV₀, hCbg, hd, hSol,
    hCenter, hf, hBounds, hJets, hMargin, hBg, hMismatch, z, hz, hDip⟩
  have hZero : b0Vchart n 0 = 0 := by
    unfold b0Vchart
    rw [abs_zero, Real.zero_rpow (chartExp_pos (by omega : 1 ≤ n)).ne', neg_zero]
  have hSeam : (0 : ℝ) ∈ Icc (u / 2) 0 := ⟨by linarith only [hu], le_rfl⟩
  have hSlope := (hBg 0 hSeam).1
  have hUpper := (hMargin 0 hSeam).2
  simp only [hZero] at hSlope hUpper
  exact ⟨n, Λ, u, V₀, Cbg, d, Ω, r, φ, hn, hΛ, hu, hV₀, hCbg, hd, hSol, hCenter,
    hf, hBounds, hJets, hMargin, hBg, hMismatch, z, hz, hDip,
    firstStripExteriorRadiusCrossings hu hz hSol hSlope hDip
      (hUpper.trans_lt (sub_lt_self _ hd))⟩

end CriticalCollapse.Cond
