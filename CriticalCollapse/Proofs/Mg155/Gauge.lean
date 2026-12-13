module

public import CriticalCollapse.Proofs.Mg155.Reg
public import CriticalCollapse.Proofs.Gt36P.Amended

@[expose] public section

namespace CriticalCollapse.Mg155

open Set Filter Topology

/-- the centre-normalising reparametrisation
`u_B(u) := ∫₀^u 2 ∂_v r(s,s) ds`. -/
noncomputable def uB (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, 2 * partialV D r (s, s)

/-- `Δ_p := Δ(0,a) \ {p}`, `Δ(0,a) = {0 ≤ u ≤ v ≤ a}`,
`p = (a,a)`. -/
def deltaP (a : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ a} \ {(a, a)}

lemma mem_deltaP_iff {a : ℝ} {q : ℝ × ℝ} :
    q ∈ deltaP a ↔ 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ a ∧ q.1 < a := by
  obtain ⟨u, v⟩ := q
  unfold deltaP
  rw [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq]
  change (0 ≤ u ∧ u ≤ v ∧ v ≤ a) ∧ ¬(u = a ∧ v = a) ↔ _
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    by_contra hh
    exact h4 ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3⟩, fun h => h4.ne h.1⟩

lemma deltaP_convex (a : ℝ) : Convex ℝ (deltaP a) := by
  intro x hx y hy s t hs ht hst
  rw [mem_deltaP_iff] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_⟩
  rcases hs.eq_or_lt with h0 | h0
  · have : t = 1 := by linarith
    subst this; rw [← h0]; linarith
  · nlinarith [mul_pos h0 (sub_pos.mpr hx4), mul_nonneg ht (sub_pos.mpr hy4).le]

lemma deltaP_uniqueDiffOn {a : ℝ} (ha : 0 < a) : UniqueDiffOn ℝ (deltaP a) := by
  apply uniqueDiffOn_convex (deltaP_convex a)
  have hO : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hsub : {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a} ⊆ deltaP a := by
    intro q hq
    rw [mem_deltaP_iff]
    exact ⟨hq.1.le, hq.2.1.le, hq.2.2.le, hq.2.1.trans hq.2.2⟩
  exact ⟨(a / 3, 2 * a / 3), interior_maximal hsub hO ⟨by linarith, by linarith, by linarith⟩⟩

lemma diag_mem_deltaP {a s : ℝ} (hs : s ∈ Ico 0 a) : (s, s) ∈ deltaP a := by
  rw [mem_deltaP_iff]; exact ⟨hs.1, le_rfl, hs.2.le, hs.2⟩

lemma fst_mem_Ico {a : ℝ} {q : ℝ × ℝ} (hq : q ∈ deltaP a) : q.1 ∈ Ico 0 a := by
  rw [mem_deltaP_iff] at hq; exact ⟨hq.1, hq.2.2.2⟩

/-- Derivative of `u_B` (FTC), at every `u ∈ [0,a)`, within `[0,a)`. -/
theorem uB_hasDerivWithinAt {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn (fun s => 2 * partialV D r (s, s)) (Ico 0 a))
    {u : ℝ} (hu : u ∈ Ico 0 a) :
    HasDerivWithinAt (uB D r) (2 * partialV D r (u, u)) (Ico 0 a) u := by
  obtain ⟨b, hub, hba⟩ := exists_between hu.2
  have hsub : Icc 0 b ⊆ Ico 0 a := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hba⟩
  have hf : ContinuousOn (fun s => 2 * partialV D r (s, s)) (Icc 0 b) := hcont.mono hsub
  have hmem : u ∈ Icc 0 b := ⟨hu.1, hub.le⟩
  have : Fact (u ∈ Icc 0 b) := ⟨hmem⟩
  have hint : IntervalIntegrable (fun s => 2 * partialV D r (s, s)) MeasureTheory.volume 0 u :=
    (hf.mono (Icc_subset_Icc_right hub.le)).intervalIntegrable_of_Icc hu.1
  have h1 := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := u)
    (s := Icc 0 b) (t := Icc 0 b) hint
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u) (hf u hmem)
  exact h1.mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hub, fun x hx => ⟨hx.2.1, hx.1.le⟩⟩)

end CriticalCollapse.Mg155
