module

public import CriticalCollapse.Proofs.LocexW168.RadiusFactor
public import CriticalCollapse.Proofs.LocexLean.JetTriangleScalar
public import CriticalCollapse.Proofs.Loc4.Leibniz

@[expose] public section

namespace CriticalCollapse.LocexW168

open Set Loc4 Loc4b CriticalCollapse.DoubleNull CriticalCollapse.LocexLean
open CriticalCollapse.GtCt14

lemma iteratePartialV_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} :
    ∀ n : ℕ, EqOn f g D → EqOn ((partialV D)^[n] f) ((partialV D)^[n] g) D
  | 0, h => by simpa using h
  | n + 1, h => by
      intro p hp
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact DoubleNull.partialV_congr (iteratePartialV_congr n h) hp

lemma iteratePartialV_subConst {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) (c : ℝ) :
    ∀ j : ℕ, 1 ≤ j →
      EqOn ((partialV D)^[j] (fun p => f p - c)) ((partialV D)^[j] f) D := by
  intro j hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hstep : EqOn (partialV D (fun p => f p - c)) (partialV D f) D := by
    intro p hp
    rw [DoubleNull.partialV_sub (hD p hp) (hf p hp) (differentiableWithinAt_const c)]
    simp [partialV]
  simpa only [Function.iterate_succ_apply] using iteratePartialV_congr n hstep

/-- Temporal derivatives of a zero centre trace remain zero, with all derivatives
computed within the closed triangle. -/
theorem temporalIteratesOfZeroTrace {t₀ δ : ℝ} (hδ : 0 < δ) :
    ∀ n : ℕ, ∀ {f : ℝ × ℝ → ℝ},
      ContDiffOn ℝ n f (deltaJ t₀ δ) →
      (∀ t ∈ Icc t₀ (t₀ + δ), f (0, t) = 0) →
      ∀ t ∈ Icc t₀ (t₀ + δ),
        (partialV (deltaJ t₀ δ))^[n] f (0, t) = 0 := by
  intro n
  induction n with
  | zero =>
      intro f hf hzero t ht
      exact hzero t ht
  | succ n ih =>
      intro f hf hzero t ht
      let D := deltaJ t₀ δ
      have hD : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
      have hfprev : ContDiffOn ℝ n f D := hf.of_le (by
        exact_mod_cast (by omega : n ≤ n + 1))
      have htrace := ih hfprev hzero
      have hiter : ContDiffOn ℝ 1 ((partialV D)^[n] f) D := by
        rw [partialV_eq_dirD]
        have hfc : ContDiffOn ℝ (1 + n : ℕ) f D := by
          simpa [D, Nat.add_comm] using hf
        exact contDiffOn_iterate_dirD (e := (0, 1)) hD n 1 hfc
      have hI : UniqueDiffOn ℝ (Icc t₀ (t₀ + δ)) :=
        uniqueDiffOn_Icc (by linarith)
      have hm : ∀ s ∈ Icc t₀ (t₀ + δ), ((0 : ℝ), s) ∈ D := by
        intro s hs
        exact ⟨le_rfl, by linarith [hδ], by simpa using hs.1, by simpa using hs.2⟩
      have hzeroNext := locexJet_centre_partialV_zero hI hm
        (hiter.differentiableOn (by norm_num)) htrace ht
      simpa only [Function.iterate_succ_apply'] using hzeroNext

/-- Graph node LOCEX-W (W-b, corrected finite-regularity traces): from `r=0` and `r_ρ=1` on Γ, the traces
`d_t^i r=0` for `i≤k+2`, `d_t^j d_ρr=0` for `1≤j≤k+1`, and
`d_t^jR=0` for `1≤j≤k+1` hold with within-domain derivatives. -/
theorem locexW_radiusFiniteCentreTraces {t₀ δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (k + 2 : ℕ) r (deltaJ t₀ δ))
    (hr0 : ∀ t ∈ Icc t₀ (t₀ + δ), r (0, t) = 0)
    (hr1 : ∀ t ∈ Icc t₀ (t₀ + δ),
      partialU (deltaJ t₀ δ) r (0, t) = 1) :
    (∀ i ≤ k + 2, ∀ t ∈ Icc t₀ (t₀ + δ),
      (partialV (deltaJ t₀ δ))^[i] r (0, t) = 0) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc t₀ (t₀ + δ),
      (partialV (deltaJ t₀ δ))^[j]
        (partialU (deltaJ t₀ δ) r) (0, t) = 0) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc t₀ (t₀ + δ),
      (partialV (deltaJ t₀ δ))^[j] (loc4R t₀ δ r) (0, t) = 0) := by
  let D := deltaJ t₀ δ
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hR : ContDiffOn ℝ (k + 1 : ℕ) (loc4R t₀ δ r) D :=
    (loc4Prod_R t₀ hδ (k + 1) hr).1
  have hR0 : ∀ t ∈ Icc t₀ (t₀ + δ), (fun q => loc4R t₀ δ r q - 1) (0, t) = 0 := by
    intro t ht
    change loc4R t₀ δ r (0, t) - 1 = 0
    rw [loc4R_centre, hr1 t ht]
    norm_num
  have hU : ContDiffOn ℝ (k + 1 : ℕ) (partialU D r) D := by
    exact contDiffOn_dirD (e := (1, 0)) hD (hr.of_le (by
      exact_mod_cast (by omega : (k + 1) + 1 ≤ k + 2)))
  have hU0 : ∀ t ∈ Icc t₀ (t₀ + δ),
      (fun q => partialU D r q - 1) (0, t) = 0 := by
    intro t ht
    change partialU (deltaJ t₀ δ) r (0, t) - 1 = 0
    rw [hr1 t ht]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro i hi t ht
    have hri : ContDiffOn ℝ i r D := hr.of_le (by exact_mod_cast hi)
    exact temporalIteratesOfZeroTrace hδ i hri hr0 t ht
  · intro j hj hjk t ht
    have hUi : ContDiffOn ℝ j (fun q => partialU D r q - 1) D := by
      exact (hU.sub contDiffOn_const).of_le (by
        exact_mod_cast (by omega : j ≤ k + 1))
    have htrace := temporalIteratesOfZeroTrace hδ j hUi hU0 t ht
    have hcomm := iteratePartialV_subConst hD
      ((hU.differentiableOn (by norm_num))) (1 : ℝ) j hj
    have hmt : ((0 : ℝ), t) ∈ D := by
      change 0 ≤ 0 ∧ 0 ≤ δ / 2 ∧ t₀ + 0 ≤ t ∧ t ≤ t₀ + δ - 0
      exact ⟨le_rfl, by positivity, by simpa using ht.1, by simpa using ht.2⟩
    rw [hcomm (x := (0, t)) hmt] at htrace
    simpa using htrace
  · intro j hj hjk t ht
    have hRi : ContDiffOn ℝ j (fun q => loc4R t₀ δ r q - 1) D := by
      exact (hR.sub contDiffOn_const).of_le (by
        exact_mod_cast (by omega : j ≤ k + 1))
    have htrace := temporalIteratesOfZeroTrace hδ j hRi hR0 t ht
    have hcomm := iteratePartialV_subConst hD
      (hR.differentiableOn (by norm_num)) (1 : ℝ) j hj
    have hmt : ((0 : ℝ), t) ∈ D := by
      change 0 ≤ 0 ∧ 0 ≤ δ / 2 ∧ t₀ + 0 ≤ t ∧ t ≤ t₀ + δ - 0
      exact ⟨le_rfl, by positivity, by simpa using ht.1, by simpa using ht.2⟩
    rw [hcomm (x := (0, t)) hmt] at htrace
    simpa using htrace

end CriticalCollapse.LocexW168
