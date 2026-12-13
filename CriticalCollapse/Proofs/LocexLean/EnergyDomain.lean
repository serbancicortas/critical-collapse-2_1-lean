module

public import CriticalCollapse.Proofs.LocexLean.MovingIntegrals

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set Filter Topology Loc4 Loc4b

/-- Positive-radius part of the sideways trapezoid,.
On the trapezoid ρ≥0, this is exactly T minus Γ. -/
def energyOffCentre (u v : ℝ) : Set (ℝ × ℝ) :=
  energyTrapezoid u v ∩ {p | 0 < p.1}

/-- Exact unfrozen analysis carrier for LOCEX-E,.
Classical regularity is ContDiffOn on T and T minus Γ. Coordinate derivatives
are frozen within-domain partials. No absorption or energy estimate is assumed. -/
structure ScalarEnergySolution (u v : ℝ) (r φ : ℝ × ℝ → ℝ) (F : ℝ → ℝ) : Prop where
  radius_regular : ContDiffOn ℝ 1 r (energyOffCentre u v)
  radius_positive : ∀ q ∈ energyOffCentre u v, 0 < r q
  radial_positive : ∀ q ∈ energyOffCentre u v, 0 < partialU (energyOffCentre u v) r q
  scalar_regular : ContDiffOn ℝ 1 φ (energyTrapezoid u v)
  scalar_off_regular : ContDiffOn ℝ 2 φ (energyOffCentre u v)
  scalar_wave : ∀ q ∈ energyOffCentre u v,
    partialU (energyOffCentre u v) (partialU (energyOffCentre u v) φ) q -
    partialV (energyOffCentre u v) (partialV (energyOffCentre u v) φ) q +
    partialU (energyOffCentre u v) r q/r q*partialU (energyOffCentre u v) φ q =
    partialV (energyOffCentre u v) r q/r q*partialV (energyOffCentre u v) φ q
  datum_regular : ContDiffOn ℝ 1 F (Icc u v)
  centre_value : ∀ t ∈ Icc u v, φ (0,t) = F t
  centre_radial : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) φ (0,t) = 0

/-- Graph node LOCEX-E: the sideways trapezoid is
exactly the landed closed centre triangle with a=u and δ=v-u. -/
theorem locexE_trapezoid_eq_deltaJ (u v : ℝ) : energyTrapezoid u v = deltaJ u (v-u) := by
  ext p
  change (0 ≤ p.1 ∧ u+p.1 ≤ p.2 ∧ p.2 ≤ v-p.1) ↔
    (0 ≤ p.1 ∧ p.1 ≤ (v-u)/2 ∧ u+p.1 ≤ p.2 ∧ p.2 ≤ u+(v-u)-p.1)
  constructor
  · rintro ⟨hρ,ht1,ht2⟩
    exact ⟨hρ,by linarith,ht1,by linarith⟩
  · rintro ⟨hρ,-,ht1,ht2⟩
    exact ⟨hρ,ht1,by linarith⟩

/-- Graph node LOCEX-E: unique within-domain
derivatives and dense interior hold on the positive-radius source domain. -/
theorem locexE_offCentre_geometry {u v : ℝ} (huv : u < v) :
    UniqueDiffOn ℝ (energyOffCentre u v) ∧
      energyOffCentre u v ⊆ closure (interior (energyOffCentre u v)) := by
  have hδ : 0 < v-u := sub_pos.mpr huv
  have hT : UniqueDiffOn ℝ (energyTrapezoid u v) := by
    rw [locexE_trapezoid_eq_deltaJ]
    exact uniqueDiffOn_deltaJ u hδ
  have hcl : energyTrapezoid u v ⊆ closure (interior (energyTrapezoid u v)) := by
    rw [locexE_trapezoid_eq_deltaJ]
    exact subset_closure_interior_deltaJ u hδ
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  refine ⟨hT.inter hopen,?_⟩
  intro p hp
  have he : interior (energyOffCentre u v) =
      interior (energyTrapezoid u v) ∩ {p : ℝ × ℝ | 0 < p.1} := by
    rw [energyOffCentre,interior_inter,hopen.interior_eq]
  rw [he]
  exact hopen.closure_inter ⟨hcl hp.1,hp.2⟩

/-- Graph node LOCEX-E: restricting away from Γ
does not change a frozen first partial at positive radius. This uses locality alone. -/
theorem locexE_offCentre_partials (u v : ℝ) (f : ℝ × ℝ → ℝ) {q : ℝ × ℝ}
    (hq : 0 < q.1) :
    partialU (energyOffCentre u v) f q = partialU (energyTrapezoid u v) f q ∧
    partialV (energyOffCentre u v) f q = partialV (energyTrapezoid u v) f q := by
  have hn : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 q :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hq
  constructor <;> simp only [partialU,partialV,energyOffCentre,fderivWithin_inter hn]

/-- Graph node LOCEX-E: every positive cutoff
rectangle maps into the source's off-centre domain, with no regularity assumptions. -/
theorem locexE_cutoff_maps {u v ε s : ℝ} (hε : 0 < ε) (hs : s ≤ (v-u)/2) :
    MapsTo (trapezoidMap u v) (Icc ε s ×ˢ Icc (0 : ℝ) 1) (energyOffCentre u v) := by
  intro q hq
  have hqp : q ∈ Icc (ε,0) (s,1) := ⟨⟨hq.1.1,hq.2.1⟩,hq.1.2,hq.2.2⟩
  obtain ⟨h1,h2,h3,h4⟩ := locexE_trapezoidMap_mem hs hqp
  have hρ : 0 < (trapezoidMap u v q).1 := lt_of_lt_of_le hε h1
  exact ⟨⟨hρ.le,h3,h4⟩,hρ⟩

end CriticalCollapse.LocexLean
