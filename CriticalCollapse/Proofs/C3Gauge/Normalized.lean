module

public import CriticalCollapse.Proofs.C3Gauge.Common

@[expose] public section

namespace CriticalCollapse.C3Gauge

open Set CentreExt DoubleNull Gt05b

/-- Graph node LOC4-GAUGE: the normalized lapse
has zero full first jet on the centre; the scalar has zero radial first jet.
Only regular centre, the frozen equations, and centre lapse one are used. -/
theorem loc4Gauge_normalizedJets {Λ a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r)
    (hΩ : ∀ t ∈ Icc a b, Ω (t, t) = 1) :
    ∀ t ∈ Icc a b,
      partialU (centreTriangle a b) Ω (t, t) = 0 ∧
      partialV (centreTriangle a b) Ω (t, t) = 0 ∧
      partialU (centreTriangle a b) φ (t, t) = partialV (centreTriangle a b) φ (t, t) := by
  let D := centreTriangle a b
  have hseg : BPIds2.HasCentreSegments D := by
    simpa [D] using BPIds2.gt04_segments_inter_centreTriangle hab isOpen_univ
  have h := gt34_regularCentre_of_solution hs (fun _ hp => hp.2.1) hseg hc
  intro t ht
  have hp : (t, t) ∈ D := ⟨ht.1, le_rfl, ht.2⟩
  have hΩd := hs.2.2.1.differentiableOn (by norm_num) (t, t) hp
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal hΩd
    (fun s hs => hΩ s ⟨hs.1, hs.2.2⟩)
    (BPIds2.gt04_uniqueDiff_centreTrace hseg hp) (hs.2.1 _ hp) hp
  have hpar := (BPIds2.gt04_centre_rayParity h hp
    (mem_closure_interior_centreTriangle hab hp)
    (hs.2.2.2.2.2.2 _ hp).2.2.2.1 (hs.2.2.2.2.2.2 _ hp).2.2.2.2).1
  change partialV D (fun q => Real.log (Ω q)) (t, t) -
    partialU D (fun q => Real.log (Ω q)) (t, t) = 0 at hpar
  rw [GT03.partialU_log (hs.2.1 _ hp) hΩd (by rw [hΩ t ht]; norm_num),
    GT03.partialV_log (hs.2.1 _ hp) hΩd (by rw [hΩ t ht]; norm_num), hΩ t ht] at hpar
  exact ⟨by linarith, by linarith, BPIds2.gt04_centre_scalarParity h hp⟩

/-- Graph node LOC4-GAUGE, coordinate geometry:
the closed null triangle is exactly the landed uniqueness-class triangle
in (ρ,t) coordinates. -/
lemma loc4Gauge_deltaJ (a δ : ℝ) :
    rhoTDomain (centreTriangle a (a+δ)) = Loc4.deltaJ a δ := by
  simpa only [add_sub_cancel_left] using gt05_rhoTDomain_centreTriangle a (a+δ)

/-- Graph node LOC4-GAUGE: a normalized C² regular-centre
solution lies in the landed uniqueness class, with its C² centre trace. All
partials in both coordinate systems are within the closed triangle. -/
theorem loc4Gauge_classUJ {Λ a δ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle a (a+δ)) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle a (a+δ)) centerLine Ω r)
    (hn : ∀ t ∈ Icc a (a+δ), partialV (centreTriangle a (a+δ)) r (t,t) = 1/2)
    (hΩ : ∀ t ∈ Icc a (a+δ), Ω (t,t) = 1) :
    ContDiffOn ℝ 2 (fun t => φ (t,t)) (Icc a (a+δ)) ∧
    (pullbackRhoT r, (fun q => Real.log (pullbackRhoT Ω q)), pullbackRhoT φ) ∈
      Loc4.classUJ Λ (fun t => φ (t,t)) a δ := by
  let D := centreTriangle a (a+δ)
  let E := rhoTDomain D
  have hab : a < a+δ := by linarith
  have hD := hs.2.1
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_rhoTDomain hD
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hρ : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialU E (pullbackRhoT f) q = partialV D f (rhoTInv q) - partialU D f (rhoTInv q) :=
    fun hf q hq => partialU_pullbackRhoT (hE q hq) (hf.differentiableOn (by norm_num) _ hq)
  have ht : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialV E (pullbackRhoT f) q = partialU D f (rhoTInv q) + partialV D f (rhoTInv q) :=
    fun hf q hq => partialV_pullbackRhoT (hE q hq) (hf.differentiableOn (by norm_num) _ hq)
  have hw : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialU E (partialU E (pullbackRhoT f)) q - partialV E (partialV E (pullbackRhoT f)) q =
        -4 * partialU D (partialV D f) (rhoTInv q) :=
    fun hf q hq => waveOp_pullbackRhoT hD hf hq (mem_closure_interior_centreTriangle hab hq)
  have hseg : BPIds2.HasCentreSegments D := by
    simpa [D] using BPIds2.gt04_segments_inter_centreTriangle hab isOpen_univ
  have hrc := gt34_regularCentre_of_solution hs (fun _ hp => hp.2.1) hseg hc
  have hpos : ∀ q ∈ E \ Loc4.centreGamma, 0 < pullbackRhoT r q := by
    intro q hq
    apply hc.2.1 (rhoTInv q) ⟨hq.1, ?_⟩
    change ¬ ((rhoTInv q).1 = (rhoTInv q).2)
    have hq0 : q.1 ≠ 0 := hq.2
    simp only [rhoTInv]
    intro he
    apply hq0
    linarith
  refine ⟨hφ.comp (contDiffOn_id.prodMk contDiffOn_id) (fun _ ht => ⟨ht.1, le_rfl, ht.2⟩), ?_⟩
  simp only [Loc4.classUJ, mem_ofPred_eq]
  rw [← loc4Gauge_deltaJ]
  refine ⟨contDiffOn_pullbackRhoT hs.2.2.2.1, contDiffOn_pullbackRhoT hlog,
    contDiffOn_pullbackRhoT hφ, hpos, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have he := (hs.2.2.2.2.2.2 (rhoTInv q) hq.1).1
    have hm : pullbackRhoT r q *
        (partialU E (partialU E (pullbackRhoT φ)) q - partialV E (partialV E (pullbackRhoT φ)) q) +
        partialU E (pullbackRhoT r) q * partialU E (pullbackRhoT φ) q =
        partialV E (pullbackRhoT r) q * partialV E (pullbackRhoT φ) q := by
      rw [hw hφ q hq.1, hρ hr q hq.1, hρ hφ q hq.1, ht hr q hq.1, ht hφ q hq.1,
        pullbackRhoT_apply]
      linear_combination (-2 : ℝ) * he
    have hnz := (hpos q hq).ne'
    field_simp [hnz]
    linear_combination hm
  · intro q hq
    have he := (hs.2.2.2.2.2.2 (rhoTInv q) hq).2.1
    rw [hw hr q hq]
    change -4 * partialU D (partialV D r) (rhoTInv q) =
      2 * |Λ| * Real.exp (Real.log (Ω (rhoTInv q))) * r (rhoTInv q)
    rw [Real.exp_log (hs.2.2.2.2.2.1 _ hq), abs_of_neg hΛ]
    change -4 * partialU D (partialV D r) (rhoTInv q) =
      2 * -Λ * Ω (rhoTInv q) * r (rhoTInv q)
    linear_combination (-2 : ℝ) * he
  · intro q hq
    have he := (hs.2.2.2.2.2.2 (rhoTInv q) hq).2.2.1
    change partialU E (partialU E (pullbackRhoT (fun p => Real.log (Ω p)))) q -
      partialV E (partialV E (pullbackRhoT (fun p => Real.log (Ω p)))) q = _
    rw [hw hlog q hq, ht hφ q hq, hρ hφ q hq]
    change -4 * partialU D (partialV D (fun p => Real.log (Ω p))) (rhoTInv q) =
      (partialU D φ (rhoTInv q) + partialV D φ (rhoTInv q)) ^ 2 -
      (partialV D φ (rhoTInv q) - partialU D φ (rhoTInv q)) ^ 2 +
      2 * |Λ| * Real.exp (Real.log (Ω (rhoTInv q)))
    rw [Real.exp_log (hs.2.2.2.2.2.1 _ hq), abs_of_neg hΛ]
    nlinarith [he]
  · rintro q ⟨hq, hcq⟩
    have hq0 : q.1 = 0 := hcq
    obtain ⟨ρ,t⟩ := q
    dsimp at hq0
    subst ρ
    have hp : (t,t) ∈ D := by simpa [E, rhoTDomain, rhoTInv] using hq
    have hti : t ∈ Icc a (a+δ) := ⟨hp.1,hp.2.2⟩
    have hfirst := BPIds2.gt04_centre_firstOrder hrc hp
    have hscalar := BPIds2.gt04_centre_scalarParity hrc hp
    have hpar := (BPIds2.gt04_centre_rayParity hrc hp
      (mem_closure_interior_centreTriangle hab hp)
      (hs.2.2.2.2.2.2 _ hp).2.2.2.1 (hs.2.2.2.2.2.2 _ hp).2.2.2.2).1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pullbackRhoT_apply, rhoTInv_zero]
      exact hc.1 _ ⟨hp,rfl⟩
    · rw [hρ hr _ hq, rhoTInv_zero, hfirst.1, hn t hti]
      norm_num
    · change Real.log (Ω (rhoTInv (0,t))) = 0
      rw [rhoTInv_zero, hΩ t hti, Real.log_one]
    · change partialU E (pullbackRhoT (fun p => Real.log (Ω p))) (0,t) = 0
      rw [hρ hlog _ hq, rhoTInv_zero]
      exact hpar
    · rw [pullbackRhoT_apply, rhoTInv_zero]
    · rw [hρ hφ _ hq, rhoTInv_zero, hscalar, sub_self]

end CriticalCollapse.C3Gauge
