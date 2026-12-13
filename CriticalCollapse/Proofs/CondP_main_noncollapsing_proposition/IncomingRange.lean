module

public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.NonColl.IncomingStripRange
public import CriticalCollapse.Proofs.Reg41b.Geometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem

set_option autoImplicit false

theorem mainNoncollapsing_incomingBackgroundSlice {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 ≤ V₀) {V : ℝ} :
    (a, V) ∈ regionIIV n (b0c n) Λ a ∪ regionExt a V₀ ↔
      V ∈ Icc (b0VC n Λ a) V₀ := by
  rw [← (B0ChainA.hyp51_frozen_chart hn Λ a).1]
  have hCurve : b0VC n Λ a < 0 := b0Vchart_neg (b0vC_neg n hΛ ha)
  have hn₁ : 1 ≤ n := by omega
  constructor
  · rintro (hII | hExt)
    · obtain ⟨_, _, hLower, hNeg⟩ := (B0.reg41_region_iff hn₁ hΛ).1 hII
      exact ⟨hLower, hNeg.le.trans hV₀⟩
    · exact ⟨hCurve.le.trans hExt.2.2.1, hExt.2.2.2⟩
  · intro hV
    rcases lt_or_ge V 0 with hNeg | hNonneg
    · exact Or.inl ((B0.reg41_region_iff hn₁ hΛ).2 ⟨le_rfl, ha, hV.1, hNeg⟩)
    · exact Or.inr ⟨le_rfl, ha, hNonneg, hV.2⟩

/-- The upper incoming comparison in M4 uses the background image from
the matching curve through the full exterior width. Its left endpoint is
the matching radius, which is strictly positive. -/
theorem mainNoncollapsing_incomingBackgroundRange {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ Cbg : ℝ} (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 ≤ V₀)
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV) :
    let P := regionIIV n (b0c n) Λ a ∪ regionExt a V₀
    let L := b0VC n Λ a
    let R := fun V => rV (a, V)
    0 < R L ∧ StrictMonoOn R (Icc L V₀) ∧ ContinuousOn R (Icc L V₀) ∧
      ∀ ρ : ℝ, (∃ V, (a, V) ∈ P ∧ ρ = R V) ↔ ρ ∈ Icc (R L) (R V₀) := by
  intro P L R
  have hL : L < V₀ := (b0Vchart_neg (b0vC_neg n hΛ ha)).trans_le hV₀
  have hSlice : ∀ V, (a, V) ∈ P ↔ V ∈ Icc L V₀ := fun _ =>
    mainNoncollapsing_incomingBackgroundSlice hn hΛ ha hV₀
  have hMap : MapsTo (fun V : ℝ => (a, V)) (Icc L V₀) P := fun V hV =>
    (hSlice V).2 hV
  have hSol : IsDoubleNullSolution 3 Λ P ΩV rV φV := hBg.2.2.2.1
  have hPositive : ∀ p ∈ P, 0 < rV p ∧ 0 < partialV P rV p :=
    hBg.2.2.2.2.2.2.1
  have hDiff := hSol.2.2.2.1.differentiableOn (by norm_num)
  have hCont : ContinuousOn R (Icc L V₀) :=
    hDiff.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hMap
  have hMono : StrictMonoOn R (Icc L V₀) := by
    apply Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hCont
    intro V hV
    have hp := hMap hV
    have hDeriv := Bnc181.hasDerivWithinAt_slice_v (hDiff _ hp) hMap
    rw [hDeriv.derivWithin (uniqueDiffOn_Icc hL _ hV)]
    exact (hPositive _ hp).2
  refine ⟨(hPositive _ (hMap ⟨le_rfl, hL.le⟩)).1, hMono, hCont, ?_⟩
  intro ρ
  rw [← hCont.image_Icc_of_monotoneOn hL.le hMono.monotoneOn]
  simp only [mem_image, hSlice, eq_comm (a := ρ)]

/-- The strip width and exterior radius comparison give the actual
background preimages in M4 for the same chosen family. -/
theorem mainNoncollapsing_incomingUpperPartners {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ Cbg VSharp δ C M : ℝ} (hΛ : Λ < 0) (ha : a < 0)
    (hSharp : 0 < VSharp) (hWidth : VSharp < V₀) (hδ : 0 < δ) (hC : 0 < C) (hM : 0 ≤ M)
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV)
    {lo : ℝ → ℝ} {rT : ℝ → ℝ × ℝ → ℝ}
    (hStrip : ∀ ε ∈ Ioo 0 δ, lo ε ≤ 0 ∧
      MonotoneOn (fun W => rT ε (a, W)) (Icc (lo ε) VSharp) ∧
      rT ε (a, 0) - rT ε (a, lo ε) ≤ M * ε)
    (hExt : ∀ ε ∈ Ioo 0 δ, ∀ W ∈ Icc 0 VSharp,
      |rT ε (a, W) - rV (a, W)| ≤ C * ε) :
    ∃ ε₀ > 0, ε₀ ≤ δ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ W ∈ Icc (lo ε) VSharp,
      ∃! V, (a, V) ∈ regionIIV n (b0c n) Λ a ∪ regionExt a V₀ ∧ rT ε (a, W) = rV (a, V) := by
  have hV₀ : 0 ≤ V₀ := (hSharp.trans hWidth).le
  obtain ⟨_, hMono, hCont, _⟩ := mainNoncollapsing_incomingBackgroundRange hn hΛ ha hV₀ hBg
  obtain ⟨ε₀, hε₀, hε₀δ, hPair⟩ := NonColl.mainNoncollapsingProposition_upperPartners_of_stripWidth
    (b0Vchart_neg (b0vC_neg n hΛ ha)) hSharp hWidth hδ hC hM hMono hCont hStrip hExt
  refine ⟨ε₀, hε₀, hε₀δ, ?_⟩
  intro ε hε W hW
  obtain ⟨V, ⟨hV, hEq⟩, _⟩ := hPair ε hε W hW
  have hSlice (x : ℝ) := mainNoncollapsing_incomingBackgroundSlice hn hΛ ha hV₀ (V := x)
  have hVIcc := Ioo_subset_Icc_self hV
  refine ⟨V, ⟨(hSlice V).2 hVIcc, hEq⟩, ?_⟩
  intro V' hV'
  exact hMono.injOn ((hSlice V').1 hV'.1) hVIcc (hV'.2.symm.trans hEq)

end CriticalCollapse.Cond
