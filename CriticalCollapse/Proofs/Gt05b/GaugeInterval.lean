module

public import CriticalCollapse.Proofs.Gt05b.GaugeBack

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set Filter Topology DoubleNull

/-- Graph node GT-34: the primitive construction
works on every nondegenerate interval, including half-open and unbounded intervals.
Thus the reverse gauge need not be restricted to a closed centre segment. -/
theorem gt34_primitive_interval {I : Set ℝ} (hI : I.OrdConnected)
    (hnt : I.Nontrivial) {a : ℝ} (ha : a ∈ I) {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f I) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun t => ∫ s in a..t, f s) I ∧
    ∀ t ∈ I, HasDerivWithinAt (fun t => ∫ s in a..t, f s) (f t) I t := by
  have hU := IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hI hnt
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun t => ∫ s in a..t, f s) (f t) I t := by
    intro t ht
    have : I.OrdConnected := hI
    have : TendstoIxxClass Icc (𝓝[I] t) (𝓝[I] t) :=
      tendstoIxxClass_inf (l₁ := 𝓝 t) (l₁' := 𝓟 I)
    have : TendstoIxxClass Ioc (𝓝[I] t) (𝓝[I] t) :=
      tendstoIxxClass_of_subset (fun _ _ => Ioc_subset_Icc_self)
    have : intervalIntegral.FTCFilter t (𝓝[I] t) (𝓝[I] t) :=
      { pure_le := pure_le_nhdsWithin ht
        le_nhds := inf_le_left
        meas_gen := hI.measurableSet.nhdsWithin_isMeasurablyGenerated t }
    have hi := (hf.continuousOn.mono (hI.uIcc_subset ha ht)).intervalIntegrable
      (μ := MeasureTheory.volume)
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := I) (t := I) hi
      (hf.continuousOn.stronglyMeasurableAtFilter_nhdsWithin
        (μ := MeasureTheory.volume) hI.measurableSet t) (hf.continuousOn t ht)
  refine ⟨?_, hd⟩
  have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast, contDiffOn_succ_iff_derivWithin hU]
  exact ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp,
    hf.congr (fun t ht => (hd t ht).derivWithin (hU t ht))⟩

/-- Graph node GT-34: the primitive of `2a`
is an increasing `C^{k+1}` gauge on the entire centre interval `I`.
Positivity of `a` is the already proved GT-04(a) conclusion. -/
theorem gt34_backGauge_interval {k : ℕ} {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hnt : I.Nontrivial) {a : ℝ} (ha : a ∈ I)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hΓ : ∀ t ∈ I, (t, t) ∈ D) (hpos : ∀ t ∈ I, 0 < partialV D r (t, t)) :
    let g := centreGauge D r a
    ContDiffOn ℝ k (fun t => 2 * partialV D r (t, t)) I ∧
    IsIncrDiffeoOn (k + 1) g (Function.invFunOn g I) I (g '' I) ∧
    (∀ t ∈ I, HasDerivWithinAt g (2 * partialV D r (t, t)) I t) ∧
    (∀ t ∈ I, derivWithin g I t = 2 * partialV D r (t, t)) ∧ g a = 0 := by
  dsimp only
  have hr' : ContDiffOn ℝ k (partialV D r) D := by
    have hh : ContDiffOn ℝ ((k : ℕ∞) + 1) r D := by
      convert hr using 1
      simp
    exact contDiffOn_partialV hh hD
  have hf : ContDiffOn ℝ k (fun t => 2 * partialV D r (t, t)) I :=
    contDiffOn_const.mul (hr'.comp (contDiffOn_id.prodMk contDiffOn_id) hΓ)
  obtain ⟨hg, hd⟩ := gt34_primitive_interval hI hnt ha hf
  have hu := IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hI hnt
  have he : ∀ t ∈ I, derivWithin (centreGauge D r a) I t = 2 * partialV D r (t, t) :=
    fun t ht => (hd t ht).derivWithin (hu t ht)
  refine ⟨hf, Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos hI hnt hg (by omega)
    (fun t ht => ?_), hd, he, ?_⟩
  · rw [he t ht]
    exact mul_pos (by norm_num) (hpos t ht)
  · simp [centreGauge]

/-- Graph node GT-34: the complete reverse
map construction on an arbitrary centre interval, using GT-04 to prove the
positivity and centre lapse rather than assuming either as a proof step.
The additive freedom is fixed by `g(a)=0`. -/
theorem gt34_backGauge_of_regularCentre_interval {k : ℕ} {Λ : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : BPIds2.RegularCentre Λ D Ω2 r φ)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    {I : Set ℝ} (hI : I.OrdConnected) (hnt : I.Nontrivial)
    {a : ℝ} (ha : a ∈ I) (hΓ : ∀ t ∈ I, (t, t) ∈ D) :
    let g := centreGauge D r a
    ContDiffOn ℝ k (fun t => 2 * partialV D r (t, t)) I ∧
    IsIncrDiffeoOn (k + 1) g (Function.invFunOn g I) I (g '' I) ∧
    (∀ t ∈ I, HasDerivWithinAt g (2 * partialV D r (t, t)) I t) ∧
    (∀ t ∈ I, derivWithin g I t = 2 * partialV D r (t, t)) ∧ g a = 0 ∧
    ∀ t ∈ I, Ω2 (t, t) / (derivWithin g I t) ^ 2 = 1 := by
  have hg := gt34_backGauge_interval hI hnt ha h.uniqueDiff hr hΓ
    (fun t ht => (BPIds2.gt04_centre_firstOrder h (hΓ t ht)).2.1)
  refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, fun t ht => ?_⟩
  have hc := BPIds2.gt04_centre_firstOrder h (hΓ t ht)
  rw [hg.2.2.2.1 t ht, hc.2.2.1]
  field_simp [ne_of_gt hc.2.1]
  ring

/-- Graph node GT-34: the reverse gauge on
an arbitrary interval chart preserves the frozen solution class and gives the
centre-normalised radius derivative and lapse. The chart lies in `I × I`, so
both null labels use the same `g`. -/
theorem gt34_back_toCentreNormalised_interval {k : ℕ} {Λ a : ℝ} {I : Set ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (h : BPIds2.RegularCentre Λ D Ω2 r φ)
    (hI : I.OrdConnected) (hnt : I.Nontrivial) (ha : a ∈ I)
    (hΓ : ∀ t ∈ I, (t, t) ∈ D) (hbox : D ⊆ I ×ˢ I) :
    let g := centreGauge D r a
    let gi := Function.invFunOn g (I)
    let Db := (fun p : ℝ × ℝ => (g p.1, g p.2)) '' D
    let rb := fun p : ℝ × ℝ => r (gi p.1, gi p.2)
    let φb := fun p : ℝ × ℝ => φ (gi p.1, gi p.2)
    let Ω2b := fun p : ℝ × ℝ => Ω2 (gi p.1, gi p.2) /
      (derivWithin g (I) (gi p.1) * derivWithin g (I) (gi p.2))
    IsIncrDiffeoOn (k + 1) g gi (I) (g '' I) ∧
    (∀ t ∈ I, derivWithin g (I) t = 2 * partialV D r (t, t)) ∧
    IsDoubleNullSolution k Λ Db Ω2b rb φb ∧
    ∀ t ∈ I, (g t, g t) ∈ Db ∧
      partialV Db rb (g t, g t) = 1 / 2 ∧ Ω2b (g t, g t) = 1 := by
  dsimp only
  let g := centreGauge D r a
  let gi := Function.invFunOn g (I)
  let Db := (fun p : ℝ × ℝ => (g p.1, g p.2)) '' D
  let rb := fun p : ℝ × ℝ => r (gi p.1, gi p.2)
  let φb := fun p : ℝ × ℝ => φ (gi p.1, gi p.2)
  let Ω2b := fun p : ℝ × ℝ => Ω2 (gi p.1, gi p.2) /
    (derivWithin g (I) (gi p.1) * derivWithin g (I) (gi p.2))
  have hg := gt34_backGauge_interval hI hnt ha hsol.2.1 hsol.2.2.2.1 hΓ
    (fun t ht => (BPIds2.gt04_centre_firstOrder h (hΓ t ht)).2.1)
  have hdif : IsIncrDiffeoOn (k + 1) g gi (I) (g '' I) := hg.2.1
  have R : IsNullReparam (k + 1) g gi g gi (I) (g '' I)
      (I) (g '' I) D Db := ⟨hdif, hdif, hbox, rfl⟩
  have hrr : ∀ p ∈ D, rb (g p.1, g p.2) = r p := by
    intro p hp
    simp only [rb, hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  have hφφ : ∀ p ∈ D, φb (g p.1, g p.2) = φ p := by
    intro p hp
    simp only [φb, hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  have hΩΩ : ∀ p ∈ D, Ω2b (g p.1, g p.2) = Ω2 p /
      (derivWithin g (I) p.1 * derivWithin g (I) p.2) := by
    intro p hp
    simp only [Ω2b, hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  have hnew : IsDoubleNullSolution k Λ Db Ω2b rb φb :=
    (isDoubleNullSolution_reparam_iff R hrr hφφ hΩΩ).2 hsol
  refine ⟨hdif, hg.2.2.2.1, hnew, fun t ht => ⟨(R.mem_image (hΓ t ht)).1, ?_, ?_⟩⟩
  · have hv := (partials_r_of_reparam R (by have := hsol.1; omega) hsol.2.1
      (h.radiusRegular.of_le (by norm_num)) hrr (hΓ t ht)).2
    rw [hv, hdif.derivWithin_inv_eq (by omega) (hdif.mapsTo ht), hdif.leftInvOn ht,
      hg.2.2.2.1 t ht]
    have ha := (BPIds2.gt04_centre_firstOrder h (hΓ t ht)).2.1
    field_simp [ne_of_gt ha]
  · change Ω2b (g t, g t) = 1
    rw [hΩΩ (t, t) (hΓ t ht)]
    have he := (gt34_backGauge_of_regularCentre_interval h hsol.2.2.2.1 hI hnt ha hΓ).2.2.2.2.2 t ht
    simpa only [pow_two] using he

end CriticalCollapse.Gt05b
