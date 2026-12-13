module

public import CriticalCollapse.Proofs.GAb1.Gauge
public import CriticalCollapse.Proofs.Gt05b.GaugeSource
public import CriticalCollapse.Proofs.BPIds2.Geometry
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Loc4.ClassUJ

@[expose] public section

namespace CriticalCollapse.C3Gauge

open Set CentreExt DoubleNull Gt05b

/-- Graph node C3-G (common setting L.49): for nonpositive
cosmological constant the radius wave equation transports positive outgoing
centre derivative backwards along every horizontal segment of a closed triangle. -/
theorem c3G_outgoingPositive {k : ℕ} {Λ a b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ ≤ 0) (hab : a < b)
    (hs : IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r) :
    ∀ p ∈ centreTriangle a b, 0 < partialV (centreTriangle a b) r p := by
  let D := centreTriangle a b
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1
    exact_mod_cast (by omega : 2 ≤ k + 1))
  have hcp := gt34_centreIdentities_on_interval hs (fun _ hp => hp.2.1) hc
    ordConnected_Icc
    (show (Icc a b).Nontrivial from ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩)
    (fun _ ht => ⟨ht.1, le_rfl, ht.2⟩)
  intro p hp
  have hmap : MapsTo (fun t => (t, p.2)) (Icc p.1 p.2) D :=
    fun t ht => ⟨hp.1.trans ht.1, ht.2, hp.2.2⟩
  have hd : ∀ t ∈ Icc p.1 p.2,
      HasDerivWithinAt (fun s => partialV D r (s, p.2))
        (partialU D (partialV D r) (t, p.2)) (Icc p.1 p.2) t := by
    intro t ht
    exact (differentiableWithinAt_partialV hr hs.2.1 (hmap ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t ((hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ p.2)) hmap
  have hanti : AntitoneOn (fun t => partialV D r (t, p.2)) (Icc p.1 p.2) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have hm := hmap (interior_subset ht)
    have hw := (hs.2.2.2.2.2.2 (t, p.2) hm).2.1
    have hΩ := (hs.2.2.2.2.2.1 (t, p.2) hm).le
    have hr0 : 0 ≤ r (t, p.2) := by
      by_cases he : (t, p.2) ∈ centerLine
      · rw [hc.1 _ ⟨hm, he⟩]
      · exact (hc.2.1 _ ⟨hm, he⟩).le
    have hn := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΛ hΩ) hr0
    linarith
  have hle := hanti ⟨le_rfl, hp.2.1⟩ ⟨hp.2.1, le_rfl⟩ hp.2.1
  exact lt_of_lt_of_le (hcp p.2 ⟨hp.1.trans hp.2.1, hp.2.2⟩).1 hle

end CriticalCollapse.C3Gauge
