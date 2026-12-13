module

public import CriticalCollapse.Proofs.Gt05b.GaugeInterval

@[expose] public section

namespace CriticalCollapse.Gt05b

open Set DoubleNull

/-- Graph node GT-34, using GT-04(a):
the source solution and RC give `a>0` and `Ω²=4a²` on any nondegenerate centre
interval. No global centre-segment or closure-interior assumption is needed:
the chosen interval itself gives the unique centre-trace derivative. -/
theorem gt34_centreIdentities_on_interval {k : ℕ} {Λ : ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hside : D ⊆ {p | p.1 ≤ p.2}) (hRC : HasRegularCentreOn Λ D centerLine Ω2 r)
    {I : Set ℝ} (hI : I.OrdConnected) (hnt : I.Nontrivial)
    (hΓ : ∀ t ∈ I, (t, t) ∈ D) :
    ∀ t ∈ I, 0 < partialV D r (t, t) ∧ Ω2 (t, t) = 4 * partialV D r (t, t) ^ 2 := by
  intro t ht
  have hp := hΓ t ht
  have hr := hsol.2.2.2.1.differentiableOn
    (by exact_mod_cast (by omega : k + 1 ≠ 0)) (t, t) hp
  have htrace : UniqueDiffWithinAt ℝ {s : ℝ | (s, s) ∈ D} t :=
    ((IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hI hnt) t ht).mono hΓ
  have hzero : ∀ s, (s, s) ∈ D → r (s, s) = 0 :=
    fun s hs => hRC.1 (s, s) ⟨hs, rfl⟩
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal hr hzero
    htrace (hsol.2.1 _ hp) hp
  have hm := hRC.2.2 (t, t) ⟨hp, rfl⟩
  have hΩ := hsol.2.2.2.2.2.1 (t, t) hp
  have he : Ω2 (t, t) = 4 * partialV D r (t, t) ^ 2 := by
    unfold hawkingMass at hm
    rw [hzero t hp, show partialU D r (t, t) = -partialV D r (t, t) by linarith] at hm
    field_simp [ne_of_gt hΩ] at hm
    nlinarith
  have hnonneg : ∀ p ∈ D, 0 ≤ r p := by
    intro p hp
    by_cases hc : p ∈ centerLine
    · rw [hRC.1 p ⟨hp, hc⟩]
    · exact (hRC.2.1 p ⟨hp, hc⟩).le
  have hv := BPIds2.gt04_outgoing_nonneg (hsol.2.1 _ hp) hr hside hnonneg (hzero t hp) htan
  exact ⟨by nlinarith, he⟩

/-- Graph node GT-34, source-level reverse
construction: from the frozen solution and RC alone on the model side, every
nondegenerate centre interval has the `C^{k+1}` gauge `g'=2a`, with `a∈C^k`,
positive derivative, increasing inverse and centre lapse one. Interval parameters
only specify where the centre gauge is defined; no proof-step premise is assumed. -/
theorem gt34_modelGauge_reverse {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hside : D ⊆ {p | p.1 ≤ p.2}) (hRC : HasRegularCentreOn Λ D centerLine Ω2 r)
    {I : Set ℝ} (hI : I.OrdConnected) (hnt : I.Nontrivial) {a : ℝ} (ha : a ∈ I)
    (hΓ : ∀ t ∈ I, (t, t) ∈ D) :
    let g := centreGauge D r a
    ContDiffOn ℝ k (fun t => 2 * partialV D r (t, t)) I ∧
    IsIncrDiffeoOn (k + 1) g (Function.invFunOn g I) I (g '' I) ∧
    (∀ t ∈ I, HasDerivWithinAt g (2 * partialV D r (t, t)) I t) ∧
    (∀ t ∈ I, derivWithin g I t = 2 * partialV D r (t, t)) ∧ g a = 0 ∧
    ∀ t ∈ I, Ω2 (t, t) / (derivWithin g I t) ^ 2 = 1 := by
  have hc := gt34_centreIdentities_on_interval hsol hside hRC hI hnt hΓ
  have hg := gt34_backGauge_interval hI hnt ha hsol.2.1 hsol.2.2.2.1 hΓ
    (fun t ht => (hc t ht).1)
  refine ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, fun t ht => ?_⟩
  rw [hg.2.2.2.1 t ht, (hc t ht).2]
  field_simp [ne_of_gt (hc t ht).1]
  ring

/-- Graph node GT-34: the source-level reverse
map transports the frozen solution and achieves `∂v̄r̄=1/2`, `Ω̄²=1`. The square
`I × I` specifies the interval chart on which both coordinate labels use `g`.
No global centre segments or GT-04 carrier are added as hypotheses. -/
theorem gt34_modelGauge_reverse_transport {k : ℕ} {Λ a : ℝ} {I : Set ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hside : D ⊆ {p | p.1 ≤ p.2}) (hRC : HasRegularCentreOn Λ D centerLine Ω2 r)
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
  have hc := gt34_centreIdentities_on_interval hsol hside hRC hI hnt hΓ
  have hg := gt34_modelGauge_reverse hsol hside hRC hI hnt ha hΓ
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
      (hsol.2.2.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))) hrr (hΓ t ht)).2
    rw [hv, hdif.derivWithin_inv_eq (by omega) (hdif.mapsTo ht), hdif.leftInvOn ht,
      hg.2.2.2.1 t ht]
    have ha := (hc t ht).1
    field_simp [ne_of_gt ha]
  · change Ω2b (g t, g t) = 1
    rw [hΩΩ (t, t) (hΓ t ht)]
    have he := hg.2.2.2.2.2 t ht
    simpa only [pow_two] using he

end CriticalCollapse.Gt05b
