module

public import CriticalCollapse.Proofs.Geom.FirstSingular
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.SingularBoundary

@[expose] public section

namespace CriticalCollapse
namespace Geom2

open Geom

/-- Graph node BP-BNE#first-singular-point (steps 1-3): let `D`
be a maximal development with `b_Γ(D) = (v_*, v_*)`, `v_* < 2 r_in`, `D ⊆ {u < v_*}`,
`T_{ρ_*} \ {b_Γ} ⊆ D` (`T_ρ := {(u,v) ∈ T : v ≤ 2ρ}`, `ρ_* = v_*/2`) and `𝓑₀(D) = ∅`. Then for every `v' ∈ (v_*, 2 r_in)` there is `u₁ ∈ (0, v_*)` with
`(u₁, v') ∈ T \ D`, and a first singular point `x* = (u*, v*) ≤ (u₁, v')` (the one given by
BP-FSP) with `0 < u* ≤ u₁ < v_* < v* ≤ v' < 2 r_in`, `x* ∈ closure D \ D`, `x* ∉ 𝓑₀` and
`x* ∉ b_Γ`. -/
theorem bpBne_firstSingularPoint {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) {vS : ℝ}
    (hb : centerEndpoint D = {(vS, vS)}) (_hvS : vS < 2 * rIn)
    (_hDu : ∀ p ∈ D, p.1 < vS)
    (hT : {p | p ∈ domainOfDependence rIn ∧ p.2 ≤ vS} \ {(vS, vS)} ⊆ D)
    (hB0 : centralSingularBoundary D = ∅)
    {v' : ℝ} (hv'1 : vS < v') (hv'2 : v' < 2 * rIn) :
    ∃ u₁ : ℝ, 0 < u₁ ∧ u₁ < vS ∧ (u₁, v') ∈ domainOfDependence rIn \ D ∧
      ∃ x : ℝ × ℝ, IsFirstSingularPoint rIn D x ∧ x.1 ≤ u₁ ∧ x.2 ≤ v' ∧
        0 < x.1 ∧ x.1 < vS ∧ vS < x.2 ∧ x.2 < 2 * rIn ∧
        x ∈ closure D \ D ∧ x ∉ centralSingularBoundary D ∧ x ∉ centerEndpoint D := by
  have hDev := hD.1
  obtain ⟨-, hDT, -, -, hCone, -⟩ := hDev
  -- `b_Γ ∈ closure (D ∩ Γ) ⊆ T`, and `b_Γ ∉ D` forces `v_* > 0`.
  have hbmem : (vS, vS) ∈ centerEndpoint D := by rw [hb]; exact Set.mem_singleton _
  have hbT : (vS, vS) ∈ domainOfDependence rIn := by
    have h1 : closure (D ∩ centerLine) ⊆ domainOfDependence rIn :=
      closure_minimal (Set.inter_subset_left.trans hDT) (isClosed_domainOfDependence rIn)
    exact h1 hbmem.1
  have hvS0 : 0 < vS := by
    rcases lt_or_eq_of_le hbT.1 with h | h
    · exact h
    · exfalso
      apply hbmem.2
      have h0 : vS = 0 := h.symm
      refine ⟨hCone ⟨h0, by show (0:ℝ) ≤ vS; rw [h0], by show vS ≤ 2 * rIn; linarith⟩, rfl⟩
  -- Step 1: `(v_*, v') ∉ closure D`, since otherwise it would lie on `𝓑₀`.
  have hncl : (vS, v') ∉ closure D := by
    intro hcl
    have : (vS, v') ∈ centralSingularBoundary D := ⟨hcl, (vS, vS), hbmem, rfl, hv'1⟩
    rw [hB0] at this; exact this
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hncl)
  -- `u₁ := max (v_*/2) (v_* - ε/2)`.
  set u₁ := max (vS / 2) (vS - ε / 2) with hu₁
  have hu₁pos : 0 < u₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hu₁lt : u₁ < vS := max_lt (by linarith) (by linarith)
  have hu₁T : (u₁, v') ∈ domainOfDependence rIn :=
    ⟨hu₁pos.le, by show u₁ ≤ v'; linarith, hv'2.le⟩
  have hu₁D : (u₁, v') ∉ D := by
    intro hm
    have hdist : dist (u₁, v') (vS, v') < ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_left (abs_nonneg _), abs_of_neg (by linarith)]
      have : vS - ε / 2 ≤ u₁ := le_max_right _ _
      linarith
    exact (hball hdist : (u₁, v') ∈ (closure D)ᶜ) (subset_closure hm)
  refine ⟨u₁, hu₁pos, hu₁lt, ⟨hu₁T, hu₁D⟩, ?_⟩
  -- Step 2: the first singular point from BP-FSP.
  obtain ⟨-, -, ⟨x, hx⟩, hall⟩ := bpFsp_firstSingularPoint hD.1 ⟨hu₁T, hu₁D⟩
  obtain ⟨hfs, hxu, hxv⟩ := hall x hx
  have hxT := hfs.1.1
  have hxD := hfs.1.2
  have hx1pos : 0 < x.1 := by
    rcases lt_or_eq_of_le hxT.1 with h | h
    · exact h
    · exfalso; apply hxD
      exact hCone ⟨h.symm, le_trans hxT.1 hxT.2.1, hxT.2.2⟩
  have hx1lt : x.1 < vS := lt_of_le_of_lt hxu hu₁lt
  have hx2gt : vS < x.2 := by
    by_contra hle
    push Not at hle
    apply hxD
    refine hT ⟨⟨hxT, hle⟩, fun h => ?_⟩
    have : x.1 = vS := congrArg Prod.fst h
    linarith
  have hx2lt : x.2 < 2 * rIn := lt_of_le_of_lt hxv hv'2
  -- Step 3: `x* = lim (u*, v* - 1/j)` with the approximants in `P(x*) \ {x*} ⊆ D`.
  have hxcl : x ∈ closure D := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    set η := min (δ / 2) (x.2 - x.1) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hmem : (x.1, x.2 - η) ∈ D := by
      apply hfs.2
      refine ⟨⟨⟨hxT.1, ?_, by linarith [hxT.2.2]⟩, le_rfl, by show x.2 - η ≤ x.2; linarith⟩, ?_⟩
      · show x.1 ≤ x.2 - η
        have : η ≤ x.2 - x.1 := min_le_right _ _
        linarith
      · intro h
        have : x.2 - η = x.2 := congrArg Prod.snd h
        linarith
    refine ⟨(x.1, x.2 - η), hmem, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      max_eq_right (abs_nonneg _)]
    rw [show x.2 - (x.2 - η) = η by ring, abs_of_pos hη0]
    have : η ≤ δ / 2 := min_le_left _ _
    linarith
  refine ⟨x, hfs, hxu, hxv, hx1pos, hx1lt, hx2gt, hx2lt, ⟨hxcl, hxD⟩, ?_, ?_⟩
  · simp [hB0]
  · rw [hb]
    intro h
    have : x.1 = vS := congrArg Prod.fst h
    linarith

end Geom2
end CriticalCollapse
