module

public import CriticalCollapse.Proofs.Ri211.BndPos

@[expose] public section
namespace CriticalCollapse.Tr215
open Set MeasureTheory DoubleNull LocRi191 Geom Ri211

/-- Graph node BND-POSp (review C-3, L72–81): on any backward strip
where the radius is nonnegative, the BND-POS segment argument gives the
same outgoing derivative lower bound, using the full-domain partials. -/
theorem bndPosp_derivative_of_nonneg_past {k : ℕ} {Λ u₁ uS X₂ c₁ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (kM u₁ uS X₂) Ω r φ)
    (hΛ : Λ ≤ 0)
    (hcentre : ∀ p ∈ kM u₁ uS X₂, p.1 = p.2 →
      r p = 0 ∧ partialV (kM u₁ uS X₂) r p = 1/2)
    (hcone : ∀ t ∈ Icc uS X₂, c₁ ≤ partialV (kM u₁ uS X₂) r (uS,t))
    {p : ℝ × ℝ} (hp : p ∈ kM u₁ uS X₂)
    (hr : ∀ q ∈ kM u₁ uS X₂, tauM q ≤ tauM p → 0 ≤ r q) :
    min (1/2) c₁ ≤ partialV (kM u₁ uS X₂) r p := by
  let w := min uS p.2
  have hpw : p.1 ≤ w := le_min hp.2.1 hp.2.2.1
  have hseg : ∀ t ∈ Icc p.1 w, (t,p.2) ∈ kM u₁ uS X₂ := by
    intro t ht
    exact ⟨hp.1.trans ht.1,ht.2.trans (min_le_left _ _),
      ht.2.trans (min_le_right _ _),hp.2.2.2⟩
  have hm := bndPos_segment hs hΛ hpw hseg (fun t ht =>
    hr (t,p.2) (hseg t ht) (by dsimp [tauM]; linarith [ht.1]))
  apply le_trans _ hm
  rcases le_total p.2 uS with hv | hv
  · have hw : w = p.2 := min_eq_right hv
    have hc := (hcentre _ (hseg w ⟨hpw,le_rfl⟩) hw).2
    rw [hc]
    exact min_le_left _ _
  · have hw : w = uS := min_eq_left hv
    rw [hw]
    exact (min_le_right _ _).trans (hcone p.2 ⟨hv,hp.2.2.2⟩)

/-- Graph node BND-POSp (review C-3, L72–81): compactness rules out a
first nonpositive outgoing derivative. Only the original solution equations,
centre normalization, and positive cone derivative enter the argument. -/
theorem bndPosp_outgoing_pos {k : ℕ} {Λ u₁ uS X₂ c₁ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (kM u₁ uS X₂) Ω r φ)
    (hΛ : Λ ≤ 0) (hc₁ : 0 < c₁)
    (hcentre : ∀ p ∈ kM u₁ uS X₂, p.1 = p.2 →
      r p = 0 ∧ partialV (kM u₁ uS X₂) r p = 1/2)
    (hcone : ∀ t ∈ Icc uS X₂, c₁ ≤ partialV (kM u₁ uS X₂) r (uS,t)) :
    ∀ p ∈ kM u₁ uS X₂, 0 < partialV (kM u₁ uS X₂) r p := by
  let K := kM u₁ uS X₂
  let V := partialV K r
  have hr2 : ContDiffOn ℝ 2 r K := hs.2.2.2.1.of_le (by
    have hk := hs.1
    norm_cast at hk ⊢
    omega)
  have hr1 : ContDiffOn ℝ 1 r K := hr2.of_le (by norm_num)
  have hvc : ContinuousOn V K := (contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  intro z hz
  by_contra hbad
  have hbad' : V z ≤ 0 := le_of_not_gt hbad
  let B := {p ∈ K | V p ≤ 0}
  have hBc : IsCompact B := (isCompact_kM u₁ uS X₂).of_isClosed_subset
    ((isClosed_kM u₁ uS X₂).isClosed_le hvc continuousOn_const) (fun _ hp => hp.1)
  obtain ⟨p,hp,hmin⟩ := hBc.exists_isMinOn ⟨z,hz,hbad'⟩
    ((show Continuous tauM by unfold tauM; fun_prop).continuousOn)
  have hprior : ∀ q ∈ K, tauM q < tauM p → 0 < V q := by
    intro q hq ht
    by_contra hqV
    have hh := hmin (show q ∈ B from ⟨hq,le_of_not_gt hqV⟩)
    exact (not_le_of_gt ht) hh
  have hrad : ∀ q ∈ K, tauM q ≤ tauM p → 0 ≤ r q := by
    intro q hq ht
    have hseg : ∀ t ∈ Icc q.1 q.2, (q.1,t) ∈ K :=
      fun t ht => ⟨hq.1,hq.2.1,ht.1,ht.2.trans hq.2.2.2⟩
    have hi := Energy2.integral_partialV_segment (a := q.1) (b := q.2) (u := q.1) hs.2.1 hr1
      (by simpa only [uIcc_of_le hq.2.2.1] using hseg)
    have hint : IntervalIntegrable (fun t => V (q.1,t)) volume q.1 q.2 :=
      (hvc.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hq.2.2.1
    have hn := intervalIntegral.integral_mono_on_of_le_Ioo hq.2.2.1
      (intervalIntegrable_const (c := (0:ℝ))) hint (fun t ht' =>
        (hprior (q.1,t) (hseg t ⟨ht'.1.le,ht'.2.le⟩) (by
          dsimp [tauM] at ht ⊢
          linarith [ht'.2])).le)
    rw [intervalIntegral.integral_zero,hi,
      (hcentre _ (hseg q.1 ⟨le_rfl,hq.2.2.1⟩) rfl).1,sub_zero] at hn
    exact hn
  have hlo := bndPosp_derivative_of_nonneg_past hs hΛ hcentre hcone hp.1 hrad
  have hc : 0 < min (1/2:ℝ) c₁ := lt_min (by norm_num) hc₁
  exact (not_lt_of_ge hp.2) (hc.trans_le hlo)

/-- Graph node BND-POSp ( C-3, L72–81): a
classical C3 solution on K_M with centre conditions and positive cone
derivative obeys both radius and outgoing derivative lower bounds,
without any radius sign premise. Lambda < 0 and u1 < uS < X2 are the
standing conventions of and L45. -/
theorem bndPosp {Λ u₁ uS X₂ c₁ : ℝ} {a : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (_h1 : u₁ < uS) (h2 : uS < X₂) (hc₁ : 0 < c₁)
    (hs : IsDoubleNullSolution 3 Λ (kM u₁ uS X₂) Ω r φ)
    (hcentre : ∀ p ∈ kM u₁ uS X₂, p.1 = p.2 →
      r p = 0 ∧ partialV (kM u₁ uS X₂) r p = 1/2 ∧
        Ω p = 1 ∧ φ p = a p.1)
    (hcone : ∀ t ∈ Icc uS X₂,
      c₁ ≤ derivWithin (fun s => r (uS,s)) (Icc uS X₂) t) :
    ∀ p ∈ kM u₁ uS X₂,
      min (1/2) c₁ * (p.2-p.1) ≤ r p ∧
      min (1/2) c₁ ≤ partialV (kM u₁ uS X₂) r p := by
  let K := kM u₁ uS X₂
  have hr2 : ContDiffOn ℝ 2 r K := hs.2.2.2.1.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r K := hr2.of_le (by norm_num)
  have hc : ∀ p ∈ K, p.1 = p.2 → r p = 0 ∧ partialV K r p = 1/2 := by
    intro p hp he
    exact ⟨(hcentre p hp he).1,(hcentre p hp he).2.1⟩
  have hconeV : ∀ t ∈ Icc uS X₂, c₁ ≤ partialV K r (uS,t) := by
    intro t ht
    have hmem : ∀ s ∈ Icc uS X₂, (uS,s) ∈ K :=
      fun s hs => ⟨_h1.le,le_rfl,hs.1,hs.2⟩
    have hd := hr1.differentiableOn (by norm_num) _ (hmem t ht)
    have hl : HasDerivWithinAt (fun s : ℝ => (uS,s)) (0,1) (Icc uS X₂) t :=
      (hasDerivWithinAt_const t _ uS).prodMk (hasDerivWithinAt_id t _)
    have hh : HasDerivWithinAt (fun s => r (uS,s))
        (partialV K r (uS,t)) (Icc uS X₂) t :=
      hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hl hmem
    have hb := hcone t ht
    rwa [hh.derivWithin (uniqueDiffOn_Icc h2 t ht)] at hb
  have hpos := bndPosp_outgoing_pos hs hΛ.le hc₁ hc hconeV
  have hvc := (contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  have hrad : ∀ q ∈ K, 0 ≤ r q := by
    intro q hq
    have hseg : ∀ t ∈ Icc q.1 q.2, (q.1,t) ∈ K :=
      fun t ht => ⟨hq.1,hq.2.1,ht.1,ht.2.trans hq.2.2.2⟩
    have hi := Energy2.integral_partialV_segment (a := q.1) (b := q.2) (u := q.1) hs.2.1 hr1
      (by simpa only [uIcc_of_le hq.2.2.1] using hseg)
    have hn := intervalIntegral.integral_nonneg (μ := volume) hq.2.2.1
      (fun t ht => (hpos _ (hseg t ht)).le)
    rw [hi,(hc _ (hseg q.1 ⟨le_rfl,hq.2.2.1⟩) rfl).1,sub_zero] at hn
    exact hn
  have hV : ∀ p ∈ K, min (1/2) c₁ ≤ partialV K r p := by
    intro p hp
    exact bndPosp_derivative_of_nonneg_past hs hΛ.le hc hconeV hp
      (fun q hq _ => hrad q hq)
  intro p hp
  refine ⟨?_,hV p hp⟩
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ K :=
    fun t ht => ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hi := Energy2.integral_partialV_segment (a := p.1) (b := p.2) (u := p.1) hs.2.1 hr1
    (by simpa only [uIcc_of_le hp.2.2.1] using hseg)
  have hint : IntervalIntegrable (fun t => partialV K r (p.1,t)) volume p.1 p.2 :=
    (hvc.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hp.2.2.1
  have hh := intervalIntegral.integral_mono_on hp.2.2.1 intervalIntegrable_const hint
    (fun t ht => hV _ (hseg t ht))
  rw [intervalIntegral.integral_const,hi,(hc _ (hseg p.1 ⟨le_rfl,hp.2.2.1⟩) rfl).1,
    sub_zero] at hh
  simpa only [smul_eq_mul,mul_comm] using hh

end CriticalCollapse.Tr215
