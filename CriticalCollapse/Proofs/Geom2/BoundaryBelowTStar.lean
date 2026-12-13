module

public import CriticalCollapse.Proofs.Geom.Slice

@[expose] public section

namespace CriticalCollapse
namespace Geom2

open Geom

/-- Helper: under the slice structure of SPB-SLICE(a), the left
limit `β(u⁻) = inf_{0 ≤ s < u} β(s)` satisfies `β(u⁻) ≤ β(0)` for `u ∈ (0, t*)`. -/
theorem sliceBetaLeft_le_zero {rIn tS : ℝ} {D : Set (ℝ × ℝ)} (htS : tS < 2 * rIn)
    (hslice : ∀ u, 0 ≤ u → u < tS →
        ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Icc u (2 * rIn) ∧ sliceBeta rIn D u = 2 * rIn) ∨
        ({v | ((u, v) : ℝ × ℝ) ∈ D} = Set.Ico u (sliceBeta rIn D u) ∧
          tS < sliceBeta rIn D u ∧ sliceBeta rIn D u ≤ 2 * rIn))
    {u : ℝ} (hu0 : 0 < u) (hut : u < tS) :
    sliceBetaLeft rIn D u ≤ sliceBeta rIn D 0 := by
  have hne : u ≠ 0 := hu0.ne'
  simp only [sliceBetaLeft, hne, ite_false]
  have hbdd : BddBelow (sliceBeta rIn D '' Set.Ico 0 u) := by
    refine ⟨tS, ?_⟩
    rintro _ ⟨s, ⟨hs0, hsu⟩, rfl⟩
    rcases hslice s hs0 (lt_trans hsu hut) with h | h
    · rw [h.2]; exact htS.le
    · exact h.2.1.le
  exact csInf_le hbdd ⟨0, ⟨le_rfl, hu0⟩, rfl⟩

/-- Graph node SPB-BDRY0: let `D` be a development with
`b_Γ = {(t*, t*)}`, `t* < 2 r_in` and `[0, t*) × {t*} ⊆ D` (the hypotheses of SPB-SLICE), and
let `u_e ∈ (0, t*]` be the number of SPB-SLICE(b) (`{u ∈ [0,t*) : (u, 2 r_in) ∈ D} = [0, u_e)`).
Then:
* the convention `β(u_e⁻) = 2 r_in` (for `u_e < t*`) agrees with the left limit `β(u⁻)`;
* for every `q` with `u_q < t*`: `q ∈ closure(D) \ D ↔ u_q ≥ u_e ∧ β(u_q) ≤ v_q ≤ β(u_q⁻)`;
* hence `(closure(D) \ D) ∩ {u < t*} = ⋃_{u ∈ [u_e, t*)} {u} × [β(u), β(u⁻)]`;
* `closure(D) \ D` is closed (Remark, L.95). -/
theorem spbBdry0_boundaryBelowTStar {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    (hline : ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D) :
    ∃ uE : ℝ, (0 < uE ∧ uE ≤ tS ∧
        {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} = Set.Ico 0 uE) ∧
      (uE < tS → sliceBetaLeft rIn D uE = 2 * rIn) ∧
      (∀ q : ℝ × ℝ, q.1 < tS →
        (q ∈ closure D \ D ↔
          uE ≤ q.1 ∧ sliceBeta rIn D q.1 ≤ q.2 ∧ q.2 ≤ sliceBetaLeft rIn D q.1)) ∧
      ((closure D \ D) ∩ {q | q.1 < tS} =
        ⋃ u ∈ Set.Ico uE tS, {u} ×ˢ Set.Icc (sliceBeta rIn D u) (sliceBetaLeft rIn D u)) ∧
      IsClosed (closure D \ D) := by
  obtain ⟨⟨-, hslice, -⟩, ⟨uE, ⟨huE0, huEt, hU⟩, -⟩, -⟩ := spbSlice_partsABC hD hb htS hline
  obtain ⟨-, -, hβ0, hcl⟩ := spbSlice_partD hD hb htS hline
  obtain ⟨-, hDT, ⟨U, hUo, hDU⟩, -⟩ := hD
  have hmemU : ∀ u, 0 ≤ u → u < tS → (((u, 2 * rIn) : ℝ × ℝ) ∈ D ↔ u < uE) := by
    intro u hu0 hut
    have : u ∈ {u | u ∈ Set.Ico 0 tS ∧ ((u, 2 * rIn) : ℝ × ℝ) ∈ D} ↔ u ∈ Set.Ico 0 uE := by
      rw [hU]
    simp only [Set.mem_ofPred_eq, Set.mem_Ico] at this
    constructor
    · intro h; exact (this.mp ⟨⟨hu0, hut⟩, h⟩).2
    · intro h; exact (this.mpr ⟨hu0, h⟩).2
  -- the pointwise characterisation
  have hiff : ∀ q : ℝ × ℝ, q.1 < tS →
      (q ∈ closure D \ D ↔
        uE ≤ q.1 ∧ sliceBeta rIn D q.1 ≤ q.2 ∧ q.2 ≤ sliceBetaLeft rIn D q.1) := by
    intro q hqt
    constructor
    · rintro ⟨hqc, hqD⟩
      have hq : q ∈ closure D ∩ {q | q.1 < tS} := ⟨hqc, hqt⟩
      rw [hcl] at hq
      obtain ⟨hqT, -, hqle⟩ := hq
      rcases hslice q.1 hqT.1 hqt with h | h
      · exfalso; apply hqD
        have : q.2 ∈ {v | ((q.1, v) : ℝ × ℝ) ∈ D} := by
          rw [h.1]; exact ⟨hqT.2.1, hqT.2.2⟩
        exact this
      · refine ⟨?_, ?_, hqle⟩
        · by_contra hlt
          push Not at hlt
          have h2 : (2 * rIn) ∈ {v | ((q.1, v) : ℝ × ℝ) ∈ D} :=
            (hmemU q.1 hqT.1 hqt).mpr hlt
          rw [h.1] at h2
          linarith [h2.2, h.2.2]
        · by_contra hlt
          push Not at hlt
          apply hqD
          have : q.2 ∈ {v | ((q.1, v) : ℝ × ℝ) ∈ D} := by
            rw [h.1]; exact ⟨hqT.2.1, hlt⟩
          exact this
    · rintro ⟨hue, hβ, hβL⟩
      have hq0 : 0 < q.1 := lt_of_lt_of_le huE0 hue
      have hnot2 : ((q.1, 2 * rIn) : ℝ × ℝ) ∉ D := by
        rw [hmemU q.1 hq0.le hqt]; exact not_lt.mpr hue
      rcases hslice q.1 hq0.le hqt with h | h
      · exfalso; apply hnot2
        have : (2 * rIn) ∈ {v | ((q.1, v) : ℝ × ℝ) ∈ D} := by
          rw [h.1]; exact ⟨by linarith, le_rfl⟩
        exact this
      · have hqT : q ∈ domainOfDependence rIn := by
          refine ⟨hq0.le, by linarith [h.2.1], ?_⟩
          have := sliceBetaLeft_le_zero htS hslice hq0 hqt
          linarith
        have hqc : q ∈ closure D ∩ {q | q.1 < tS} := by
          rw [hcl]; exact ⟨hqT, hqt, hβL⟩
        refine ⟨hqc.1, fun hqD => ?_⟩
        have : q.2 ∈ {v | ((q.1, v) : ℝ × ℝ) ∈ D} := hqD
        rw [h.1] at this
        linarith [this.2]
  refine ⟨uE, ⟨huE0, huEt, hU⟩, ?_, hiff, ?_, ?_⟩
  · -- the convention `β(u_e⁻) = 2 r_in`
    intro hlt
    have hne : uE ≠ 0 := huE0.ne'
    simp only [sliceBetaLeft, hne, ite_false]
    have himg : sliceBeta rIn D '' Set.Ico 0 uE = {2 * rIn} := by
      ext x
      simp only [Set.mem_image, Set.mem_Ico, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, ⟨hs0, hsu⟩, rfl⟩
        have hin : ((s, 2 * rIn) : ℝ × ℝ) ∈ D := (hmemU s hs0 (lt_trans hsu hlt)).mpr hsu
        simp [sliceBeta, hin]
      · rintro rfl
        have hin : ((0, 2 * rIn) : ℝ × ℝ) ∈ D := (hmemU 0 le_rfl (lt_of_lt_of_le huE0 huEt)).mpr huE0
        exact ⟨0, ⟨le_rfl, huE0⟩, by simp [sliceBeta, hin]⟩
    rw [himg, csInf_singleton]
  · ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Icc, Set.mem_Ico, exists_prop]
    constructor
    · rintro ⟨hq, hqt⟩
      obtain ⟨hue, hβ, hβL⟩ := (hiff q hqt).mp hq
      exact ⟨q.1, ⟨hue, hqt⟩, rfl, hβ, hβL⟩
    · rintro ⟨u, ⟨hue, hut⟩, rfl, hβ, hβL⟩
      exact ⟨(hiff q hut).mpr ⟨hue, hβ, hβL⟩, hut⟩
  · -- `closure D \ D = closure D ∩ (T \ U)`, an intersection of closed sets
    have hclT : closure D ⊆ domainOfDependence rIn :=
      closure_minimal hDT (isClosed_domainOfDependence rIn)
    have heq : closure D \ D = closure D ∩ Uᶜ := by
      ext q
      constructor
      · rintro ⟨hqc, hqD⟩
        exact ⟨hqc, fun hqU => hqD (hDU ▸ ⟨hqU, hclT hqc⟩)⟩
      · rintro ⟨hqc, hqU⟩
        exact ⟨hqc, fun hqD => hqU (hDU ▸ hqD).1⟩
    rw [heq]
    exact isClosed_closure.inter hUo.isClosed_compl

end Geom2
end CriticalCollapse
