module

public import Mathlib
public import CriticalCollapse.Proofs.BPIds2.Centre
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set Filter Topology DoubleNull

/-- The reverse gauge primitive,: the additive constant
is fixed by `g(a)=0`, and its integrand is twice the model centre radius derivative. -/
noncomputable def centreGauge (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ s in a..t, 2 * partialV D r (s, s)

/-- Graph node GT-34, elementary primitive step:
a `C^k` function on a closed nondegenerate interval has a `C^{k+1}` primitive,
with one-sided derivatives at the endpoints. -/
theorem gt34_primitive {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Icc a b)) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun t => ∫ s in a..t, f s) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => ∫ s in a..t, f s) (f t) (Icc a b) t := by
  have hd : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun t => ∫ s in a..t, f s) (f t) (Icc a b) t := by
    intro t ht
    have hi := (hf.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) ht.1
    have : Fact (t ∈ Icc a b) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (s := Icc a b) (t := Icc a b) hi
      (hf.continuousOn.stronglyMeasurableAtFilter_nhdsWithin
        (μ := MeasureTheory.volume) measurableSet_Icc t) (hf.continuousOn t ht)
  refine ⟨?_, hd⟩
  have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨fun t ht => (hd t ht).differentiableWithinAt, by simp,
    hf.congr (fun t ht => (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht))⟩

/-- Graph node GT-34: on any closed nondegenerate
centre interval in the model chart the reverse gauge exists, is `C^{k+1}` and
an increasing diffeomorphism, and satisfies `g'=2a` and `g(a)=0`.
The positivity is precisely the landed GT-04(a) conclusion. -/
theorem gt34_backGauge {k : ℕ} {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hΓ : ∀ t ∈ Icc a b, (t, t) ∈ D)
    (hpos : ∀ t ∈ Icc a b, 0 < partialV D r (t, t)) :
    let g := centreGauge D r a
    ContDiffOn ℝ k (fun t => 2 * partialV D r (t, t)) (Icc a b) ∧
    IsIncrDiffeoOn (k + 1) g (Function.invFunOn g (Icc a b)) (Icc a b) (g '' Icc a b) ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt g (2 * partialV D r (t, t)) (Icc a b) t) ∧
    (∀ t ∈ Icc a b, derivWithin g (Icc a b) t = 2 * partialV D r (t, t)) ∧
    g a = 0 := by
  dsimp only
  have hr' : ContDiffOn ℝ k (partialV D r) D := by
    have hh : ContDiffOn ℝ ((k : ℕ∞) + 1) r D := by
      convert hr using 1
      simp
    exact contDiffOn_partialV hh hD
  have hf : ContDiffOn ℝ k (fun t => 2 * partialV D r (t, t)) (Icc a b) :=
    contDiffOn_const.mul (hr'.comp (contDiffOn_id.prodMk contDiffOn_id) hΓ)
  obtain ⟨hg, hd⟩ := gt34_primitive hab hf
  have he : ∀ t ∈ Icc a b,
      derivWithin (centreGauge D r a) (Icc a b) t = 2 * partialV D r (t, t) :=
    fun t ht => (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hnt : (Icc a b).Nontrivial := ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
  refine ⟨hf, Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc hnt hg (by omega) (fun t ht => ?_), hd, he, ?_⟩
  · rw [he t ht]
    exact mul_pos (by norm_num) (hpos t ht)
  · simp [centreGauge]

/-- Graph node GT-34: the reverse primitive's
Jacobian gives lapse one at the centre, by the actual GT-04 centre identities. -/
theorem gt34_backGauge_centreLapse {Λ a b : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : BPIds2.RegularCentre Λ D Ω2 r φ)
    (hab : a < b) {k : ℕ} (hr : ContDiffOn ℝ (k + 1 : ℕ) r D)
    (hΓ : ∀ t ∈ Icc a b, (t, t) ∈ D) {t : ℝ} (ht : t ∈ Icc a b) :
    Ω2 (t, t) / (derivWithin (centreGauge D r a) (Icc a b) t) ^ 2 = 1 := by
  have hc := BPIds2.gt04_centre_firstOrder h (hΓ t ht)
  have hg := gt34_backGauge hab h.uniqueDiff hr hΓ
    (fun s hs => (BPIds2.gt04_centre_firstOrder h (hΓ s hs)).2.1)
  rw [hg.2.2.2.1 t ht, hc.2.2.1]
  field_simp [ne_of_gt hc.2.1]
  ring

/-- Graph node GT-34 / GT-04:
the frozen solution and regular-centre conditions supply the landed centre carrier.
The side and one-sided segment clauses are the explicit domain typing. -/
theorem gt34_regularCentre_of_solution {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hside : D ⊆ {p | p.1 ≤ p.2}) (hseg : BPIds2.HasCentreSegments D)
    (hRC : HasRegularCentreOn Λ D centerLine Ω2 r) :
    BPIds2.RegularCentre Λ D Ω2 r φ := by
  refine ⟨hsol.2.1, hsol.2.2.2.1.of_le ?_, hsol.2.2.1.of_le ?_,
    hsol.2.2.2.2.1.of_le ?_, hsol.2.2.2.2.2.1, hside, ?_, hseg, ?_, ?_,
    fun p hp => (hsol.2.2.2.2.2.2 p hp).1,
    fun p hp => (hsol.2.2.2.2.2.2 p hp).2.1⟩
  · exact_mod_cast (by have := hsol.1; omega : 2 ≤ k + 1)
  · exact_mod_cast (by have := hsol.1; omega : 1 ≤ k)
  · exact_mod_cast (by have := hsol.1; omega : 1 ≤ k)
  · intro p hp
    by_cases hc : p ∈ centerLine
    · rw [hRC.1 p ⟨hp, hc⟩]
    · exact (hRC.2.1 p ⟨hp, hc⟩).le
  · intro t ht
    exact hRC.1 (t, t) ⟨ht, rfl⟩
  · intro t ht
    exact hRC.2.2 (t, t) ⟨ht, rfl⟩

/-- Graph node GT-34, reverse direction on a
closed centre interval: transport by the constructed `g` preserves the frozen
solution class, has `g'=2a`, and gives `∂v̄ r̄=1/2` and `Ω̄²=1` on the centre.
`D ⊆ [a,b]²` specifies the chart on which this interval gauge is applied. -/
theorem gt34_back_toCentreNormalised {k : ℕ} {Λ a b : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (h : BPIds2.RegularCentre Λ D Ω2 r φ) (hab : a < b)
    (hΓ : ∀ t ∈ Icc a b, (t, t) ∈ D) (hbox : D ⊆ Icc a b ×ˢ Icc a b) :
    let g := centreGauge D r a
    let gi := Function.invFunOn g (Icc a b)
    let Db := (fun p : ℝ × ℝ => (g p.1, g p.2)) '' D
    let rb := fun p : ℝ × ℝ => r (gi p.1, gi p.2)
    let φb := fun p : ℝ × ℝ => φ (gi p.1, gi p.2)
    let Ω2b := fun p : ℝ × ℝ => Ω2 (gi p.1, gi p.2) /
      (derivWithin g (Icc a b) (gi p.1) * derivWithin g (Icc a b) (gi p.2))
    IsIncrDiffeoOn (k + 1) g gi (Icc a b) (g '' Icc a b) ∧
    (∀ t ∈ Icc a b, derivWithin g (Icc a b) t = 2 * partialV D r (t, t)) ∧
    IsDoubleNullSolution k Λ Db Ω2b rb φb ∧
    ∀ t ∈ Icc a b, (g t, g t) ∈ Db ∧
      partialV Db rb (g t, g t) = 1 / 2 ∧ Ω2b (g t, g t) = 1 := by
  dsimp only
  let g := centreGauge D r a
  let gi := Function.invFunOn g (Icc a b)
  let Db := (fun p : ℝ × ℝ => (g p.1, g p.2)) '' D
  let rb := fun p : ℝ × ℝ => r (gi p.1, gi p.2)
  let φb := fun p : ℝ × ℝ => φ (gi p.1, gi p.2)
  let Ω2b := fun p : ℝ × ℝ => Ω2 (gi p.1, gi p.2) /
    (derivWithin g (Icc a b) (gi p.1) * derivWithin g (Icc a b) (gi p.2))
  have hg := gt34_backGauge hab hsol.2.1 hsol.2.2.2.1 hΓ
    (fun t ht => (BPIds2.gt04_centre_firstOrder h (hΓ t ht)).2.1)
  have hdif : IsIncrDiffeoOn (k + 1) g gi (Icc a b) (g '' Icc a b) := hg.2.1
  have R : IsNullReparam (k + 1) g gi g gi (Icc a b) (g '' Icc a b)
      (Icc a b) (g '' Icc a b) D Db := ⟨hdif, hdif, hbox, rfl⟩
  have hrr : ∀ p ∈ D, rb (g p.1, g p.2) = r p := by
    intro p hp
    simp only [rb, hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  have hφφ : ∀ p ∈ D, φb (g p.1, g p.2) = φ p := by
    intro p hp
    simp only [φb, hdif.leftInvOn (hbox hp).1, hdif.leftInvOn (hbox hp).2]
  have hΩΩ : ∀ p ∈ D, Ω2b (g p.1, g p.2) = Ω2 p /
      (derivWithin g (Icc a b) p.1 * derivWithin g (Icc a b) p.2) := by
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
    have he := gt34_backGauge_centreLapse h hab hsol.2.2.2.1 hΓ ht
    simpa only [pow_two] using he

end CriticalCollapse.Gt05b
