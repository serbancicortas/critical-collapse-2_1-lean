module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
public import CriticalCollapse.Proofs.RiiOwnerA.SmoothExhaustion
public import CriticalCollapse.Proofs.Riabc272.Setup
public import CriticalCollapse.Proofs.Boot271.Mixed

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory Geom LocRi191 Gcc258 Riabc272 CentreExt
open scoped ContDiff

/-- Graph node RII-SM (RII-MAIN-GAPS §6.4–6.5): a global classical
centre-data solution with the source radius lower bound identifies a C^k
solution on every compact centre cutoff. Compactness supplies the qualitative
lapse bound; the continuation theorem with an empty functional family proves
cutoff inclusion. No higher-order quantitative threshold is introduced. -/
theorem riiSm_cut_from_global_solution {Λ c uIn s : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hΛ : Λ < 0) (hus : uIn < s) (hs : s < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0} Ω2 r φ)
    (hr : ∀ p : ℝ × ℝ, uIn ≤ p.1 → p.1 ≤ p.2 → p.2 < 0 →
      (1 / 4) * (p.2 - p.1) ≤ r p)
    (hcentre : ∀ t, uIn ≤ t → t < 0 → r (t,t) = 0 ∧
      partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0} r (t,t) = 1 / 2 ∧
      Ω2 (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ∃ Ωk rk φk : ℝ × ℝ → ℝ,
      ContDiffOn ℝ k Ωk {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s} ∧
      ContDiffOn ℝ (k + 1 : ℕ) rk {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s} ∧
      ContDiffOn ℝ k φk {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s} ∧
      EqOn Ω2 Ωk {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s} ∧
      EqOn r rk {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s} ∧
      EqOn φ φk {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s} := by
  let P := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s}
  let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
  obtain ⟨η, hη, XL, d, hd, ⟨Ωd, rd, φd, hdata⟩, _, _, _, _, _⟩ :=
    riaBc_cut_setup (k := k) (c := c) hk hΛ (K := 1) (by norm_num) hus hs
  have hPc : IsCompact P := (riiBc_cut_compact uIn s).1
  have hPK : IsBPast (kM uIn s (s + η)) P := by
    refine ⟨?_, ?_⟩
    · intro p hp
      exact ⟨hp.1, hp.2.1.trans hp.2.2, hp.2.1, by linarith [hp.2.2]⟩
    · intro p hp q hq hle
      exact ⟨hp.1.trans hle.1, hq.2.2.1, hle.2.trans hp.2.2⟩
  have hPD : P ⊆ D := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans_lt hs⟩
  have hΩP : ContinuousOn Ω2 P := hSol.2.2.1.continuousOn.mono hPD
  obtain ⟨M, hM⟩ := (hPc.image_of_continuousOn hΩP).bddAbove
  have hM' (p : ℝ × ℝ) (hp : p ∈ P) : Ω2 p ≤ M := hM ⟨p, hp, rfl⟩
  have hcompare (p : ℝ × ℝ) (hp : p ∈ d.domain ∩ P) :
      Ω2 p = d.lapse p ∧ r p = d.radius p ∧ φ p = d.scalar p := by
    have htriD : centreTriangle p.1 p.2 ⊆ D := by
      intro q hq
      exact ⟨hp.2.1.trans hq.1, hq.2.1, hq.2.2.trans_lt (hp.2.2.2.trans_lt hs)⟩
    have htrid : centreTriangle p.1 p.2 ⊆ d.domain := by
      intro q hq
      have hqP : q ∈ P := ⟨hp.2.1.trans hq.1, hq.2.1, hq.2.2.trans hp.2.2.2⟩
      exact d.past.2 p hp.1 q (hPK.1 hqP) ⟨hq.1, hq.2.2⟩
    exact gtContC_compareAt hΛ hSol (gtContU_solution_two d.solution) hp.2.2.1 htriD htrid
      (fun q hq hlt => (by positivity : (0 : ℝ) < (1 / 4) * (q.2 - q.1)).trans_le
        (hr q hq.1 hq.2.1 hq.2.2))
      (fun q hq hlt => d.positive q hq hlt.ne)
      (fun t ht => hcentre t (hp.2.1.trans ht.1) (ht.2.trans_lt (hp.2.2.2.trans_lt hs)))
      (fun t ht => d.centre (t,t) ⟨htrid ⟨ht.1, le_rfl, ht.2⟩, rfl⟩)
  have hcl : closure (P \ (∅ : Set (ℝ × ℝ))) = P := by
    rw [sdiff_empty, hPc.isClosed.closure_eq]
  have hEmpty : IsBPast (kM uIn s (s + η)) (∅ : Set (ℝ × ℝ)) :=
    ⟨empty_subset _, fun _ hp => hp.elim⟩
  let q : Fin 0 → (ℝ × ℝ) → ℝ := fun i => Fin.elim0 i
  have hq : ∀ i, ContinuousOn (q i) (d.domain ∩ closure (P \ ∅)) := fun i => Fin.elim0 i
  have hbs1 : ∀ i, ∀ p ∈ d.domain ∩ closure (P \ ∅),
      tauM p = 0 ∨ p ∈ (∅ : Set (ℝ × ℝ)) → q i p ≤ 1 := fun i => Fin.elim0 i
  have hbs2 : ∀ G, IsCompact G → IsBPast (kM uIn s (s + η)) G →
      (∅ : Set (ℝ × ℝ)) ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ ∅), q i p ≤ 1) →
      ∀ i, ∀ p ∈ G ∩ closure (P \ ∅), q i p ≤ 1 / 2 := by
    intro G hGc hGp h0 hG hsub i
    exact Fin.elim0 i
  have hbs3 : ∀ G, IsCompact G → IsBPast (kM uIn s (s + η)) G →
      (∅ : Set (ℝ × ℝ)) ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ ∅), q i p ≤ 1) →
      ∀ p ∈ G ∩ closure (P \ ∅), (1 / 4) * (p.2 - p.1) ≤ d.radius p ∧ d.lapse p ≤ M := by
    intro G hGc hGp h0 hG hsub p hp
    have hp' := hG hp.1
    have he := hcompare p hp'
    exact ⟨he.2.1 ▸ hr p hp'.2.1 hp'.2.2.1 (hp'.2.2.2.trans_lt hs), he.1 ▸ hM' p hp'.2⟩
  have HH := Boot271.gtContBoot_typeM (P₀ := ∅) (P := P) (m := 0)
    (c₀ := 1 / 4) (c₁ := 1 / 4) (M₀ := 1) (M₁ := M)
    hΛ hdata d hd (by norm_num) (by norm_num) isCompact_empty hEmpty hPc hPK
    (empty_subset _) (empty_subset _) q hq (fun _ hp => hp.elim) hbs1 hbs2 hbs3
  have hPd : P ⊆ d.domain := HH.1
  refine ⟨d.lapse, d.radius, d.scalar, ?_⟩
  exact ⟨d.solution.2.2.1.mono hPd, d.solution.2.2.2.1.mono hPd,
    d.solution.2.2.2.2.1.mono hPd, fun p hp => (hcompare p ⟨hPd hp, hp⟩).1,
    fun p hp => (hcompare p ⟨hPd hp, hp⟩).2.1,
    fun p hp => (hcompare p ⟨hPd hp, hp⟩).2.2⟩

/-- Graph node RII-SM (RII-MAIN-GAPS §6.5): the actual global C²
centre-data solution with the source radius bound is C-infinity, including
across C and at the relative boundary. The finite-order solutions are
constructed by continuation and identified by uniqueness, not assumed. -/
theorem riiSm_of_global_solution {Λ c uIn : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0} Ω2 r φ)
    (hr : ∀ p : ℝ × ℝ, uIn ≤ p.1 → p.1 ≤ p.2 → p.2 < 0 →
      (1 / 4) * (p.2 - p.1) ≤ r p)
    (hcentre : ∀ t, uIn ≤ t → t < 0 → r (t,t) = 0 ∧
      partialV {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0} r (t,t) = 1 / 2 ∧
      Ω2 (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    ContDiffOn ℝ ∞ Ω2 D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D := by
  intro D
  apply riiSm_of_identified_cut_solutions (fun p hp => hp.2.2)
  intro s hs k hk
  let s' := max s (uIn / 2)
  have hs' : s' < 0 := max_lt hs (by linarith)
  have hus' : uIn < s' := (by linarith : uIn < uIn / 2).trans_le (le_max_right _ _)
  obtain ⟨Ωk, rk, φk, hΩ, hrk, hφ, heΩ, her, heφ⟩ :=
    riiSm_cut_from_global_solution hk hΛ hus' hs' hSol hr hcentre
  have hsub : D ∩ {q : ℝ × ℝ | q.2 ≤ s} ⊆
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ s'} := by
    intro p hp
    exact ⟨hp.1.1, hp.1.2.1, (show p.2 ≤ s from hp.2).trans (le_max_left _ _)⟩
  exact ⟨Ωk, rk, φk, hΩ.mono hsub, hrk.mono hsub, hφ.mono hsub,
    heΩ.mono hsub, her.mono hsub, heφ.mono hsub⟩

end CriticalCollapse.RiiOwnerA
