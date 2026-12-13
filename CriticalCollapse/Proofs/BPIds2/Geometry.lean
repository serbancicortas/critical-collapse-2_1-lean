module

public import CriticalCollapse.Proofs.BPIds2.Centre

@[expose] public section

namespace CriticalCollapse.BPIds2

open Set

/-- Graph node GT-04 ( §4): relatively open pieces of a
nondegenerate centre triangle have the required one-sided diagonal segments,
including both endpoints. -/
theorem gt04_segments_inter_centreTriangle {a b : ℝ} (hab : a < b)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    HasCentreSegments (U ∩ CentreExt.centreTriangle a b) := by
  intro t hp
  have htrace : IsOpen {s : ℝ | (s, s) ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_id)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (htrace.mem_nhds hp.1)
  by_cases htb : t < b
  · let ε := min (δ / 2) ((b - t) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have heδ : ε ≤ δ / 2 := min_le_left _ _
    have heb : ε ≤ (b - t) / 2 := min_le_right _ _
    refine ⟨ε, hε, Or.inl ?_⟩
    intro s hs
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, show t + s - t = s by ring,
        abs_of_nonneg hs.1]
      linarith [hs.2]
    · exact ⟨by linarith [hp.2.1, hs.1], le_rfl, by linarith [hs.2]⟩
  · have hat : a < t := lt_of_lt_of_le hab (le_of_not_gt htb)
    let ε := min (δ / 2) ((t - a) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have heδ : ε ≤ δ / 2 := min_le_left _ _
    have hea : ε ≤ (t - a) / 2 := min_le_right _ _
    refine ⟨ε, hε, Or.inr ?_⟩
    intro s hs
    refine ⟨hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, show t - s - t = -s by ring,
        abs_neg, abs_of_nonneg hs.1]
      linarith [hs.2]
    · exact ⟨by linarith [hs.2], le_rfl, by linarith [hp.2.2.2, hs.1]⟩

/-- Graph node GT-04 ( §4): a development supplies the
one-sided centre-segment typing premise, including its initial corner. -/
theorem gt04_segments_of_isDevelopment {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) : HasCentreSegments D := by
  obtain ⟨U, hU, hEq⟩ := hdev.2.2.1
  rw [hEq]
  exact gt04_segments_inter_centreTriangle (show 0 < 2 * rIn by linarith [hdev.1]) hU

/-- Graph node GT-04: developments imply the minimal centre
carrier. This is a consumer adapter; the main GT-04 results do not assume a development. -/
theorem gt04_regularCentre_of_isDevelopment {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) : RegularCentre Λ D Ω2 r φ := by
  have hs := hdev.2.2.2.2.2.1
  refine {
    uniqueDiff := hs.2.1
    radiusRegular := hs.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
    lapseRegular := hs.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
    scalarRegular := hs.2.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)
    lapsePositive := hs.2.2.2.2.2.1
    side := fun p hp => (hdev.2.1 hp).2.1
    radiusNonneg := fun p hp => (hdev.2.2.2.2.2.2.1 p hp).1
    segments := gt04_segments_of_isDevelopment hdev
    radiusZero := fun t ht => (hdev.2.2.2.2.2.2.1 (t, t) ht).2.mpr rfl
    massZero := fun t ht => hdev.2.2.2.2.2.2.2.1 (t, t) ht rfl
    waveScalar := fun p hp => (hs.2.2.2.2.2.2 p hp).1
    waveRadius := fun p hp => (hs.2.2.2.2.2.2 p hp).2.1 }

/-- Graph node GT-04(b),(d): the closure-interior typing premise
is discharged on a development by the landed GT-02 geometry lemma. -/
theorem gt04_second_of_isDevelopment {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D) :
    partialU D (partialV D r) (t, t) = 0 ∧
    partialU D (partialU D r) (t, t) = -partialV D (partialV D r) (t, t) ∧
    derivWithin (fun s : ℝ => partialV D r (s, s)) {s : ℝ | (s, s) ∈ D} t =
      partialV D (partialV D r) (t, t) ∧
    GT03.constraintU D Ω2 r φ (t, t) = GT03.constraintV D Ω2 r φ (t, t) ∧
    GT03.constraintU D Ω2 r φ (t, t) + GT03.constraintV D Ω2 r φ (t, t) =
      -partialV D r (t, t) * DoubleNull.partialRho D (fun q => Real.log (Ω2 q)) (t, t) :=
  gt04_regularCentre_second (gt04_regularCentre_of_isDevelopment hdev) hp
    (DoubleNull.mem_closure_interior_of_isDevelopment hdev hp)

/-- Graph node GT-04(e): all Ray consequences at development
centre points, with every typing premise discharged. -/
theorem gt04_ray_of_isDevelopment {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) {t : ℝ} (hp : (t, t) ∈ D) :
    DoubleNull.partialRho D (fun q => Real.log (Ω2 q)) (t, t) = 0 ∧
    partialU D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 ∧
    partialV D (fun q => hawkingMass Λ D Ω2 r q) (t, t) = 0 ∧
    DoubleNull.partialRho D (DoubleNull.partialRho D r) (t, t) = 0 := by
  have hs := hdev.2.2.2.2.2.1
  exact gt04_centre_rayConsequences (gt04_regularCentre_of_isDevelopment hdev)
    (fun p hp => (hs.2.2.2.2.2.2 p hp).2.2.2.1)
    (fun p hp => (hs.2.2.2.2.2.2 p hp).2.2.2.2) hp
    (DoubleNull.mem_closure_interior_of_isDevelopment hdev hp)

/-- Graph node GT-04(b),(d): at relatively open centre triangles,
landed GT-03 triangle geometry supplies closure-interior typing. -/
theorem gt04_second_inter_centreTriangle {Λ a b : ℝ} (hab : a < b)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : RegularCentre Λ (U ∩ CentreExt.centreTriangle a b) Ω2 r φ)
    {t : ℝ} (hp : (t, t) ∈ U ∩ CentreExt.centreTriangle a b) :
    partialU (U ∩ CentreExt.centreTriangle a b)
      (partialV (U ∩ CentreExt.centreTriangle a b) r) (t, t) = 0 ∧
    partialU (U ∩ CentreExt.centreTriangle a b)
      (partialU (U ∩ CentreExt.centreTriangle a b) r) (t, t) =
      -partialV (U ∩ CentreExt.centreTriangle a b)
        (partialV (U ∩ CentreExt.centreTriangle a b) r) (t, t) :=
  gt04_centre_secondOrder h hp (GT03.mem_closure_interior_centreTriangle hab hU hp)

end CriticalCollapse.BPIds2
