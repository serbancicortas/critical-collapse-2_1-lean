module

public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete

@[expose] public section

namespace CriticalCollapse.FrontierCut

open Set Filter Topology B0 Elem

/-- Graph node COV-BG-LIM (COVERING L.59–62). On the fixed exterior
background, the B0-BG radius bound and E3's H5 squeeze the radius to zero
at the collapsed cone. The two rows are evaluated on the same fields. -/
theorem covBgLim (n : ℕ) {uIn0 V0 Vflat CE : ℝ}
    (huIn0 : uIn0 < 0) (hVflat : Vflat ∈ Ioo 0 V0) (r : ℝ × ℝ → ℝ)
    (hr : ∀ p ∈ regionExt uIn0 V0, r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0))
    (hH5 : ∀ p ∈ regionExt uIn0 V0, |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2)) :
    (∀ u ∈ Ico uIn0 0, |u| / 2 ≤ r (u, Vflat) ∧
      r (u, Vflat) ≤ |u| / 2 + CE * |u| ^ (b0c n ^ 2 + 2)) ∧
    Tendsto (fun u : ℝ => r (u, Vflat)) (𝓝[<] 0) (𝓝 0) := by
  have hBounds (u : ℝ) (hu : u ∈ Ico uIn0 0) :
      |u| / 2 ≤ r (u, Vflat) ∧ r (u, Vflat) ≤ |u| / 2 + CE * |u| ^ (b0c n ^ 2 + 2) := by
    have hp : (u, Vflat) ∈ regionExt uIn0 V0 := ⟨hu.1, hu.2, hVflat.1.le, hVflat.2.le⟩
    have hLo := hr (u, Vflat) hp
    have hHi := (le_abs_self _).trans (hH5 (u, Vflat) hp)
    change r (u, Vflat) + u / 2 ≤ CE * |u| ^ (b0c n ^ 2 + 2) at hHi
    exact ⟨hLo.2.trans hLo.1, by rw [abs_of_neg hu.2] at hHi ⊢; linarith only [hHi]⟩
  refine ⟨hBounds, ?_⟩
  have hAbs : Tendsto (fun u : ℝ => |u|) (𝓝[<] 0) (𝓝 0) := by
    simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hExp : 0 < b0c n ^ (2 : ℕ) + 2 := by positivity
  have hPow : Tendsto (fun u : ℝ => |u| ^ (b0c n ^ (2 : ℕ) + 2))
      (𝓝[<] 0) (𝓝 0) := by
    exact hAbs.rpow_const_nhds_zero hExp
  have hHalf : Tendsto (fun u : ℝ => |u| / 2) (𝓝[<] 0) (𝓝 0) := by
    simpa only [zero_div] using hAbs.div_const 2
  have hUpper : Tendsto (fun u : ℝ => |u| / 2 + CE * |u| ^ (b0c n ^ (2 : ℕ) + 2))
      (𝓝[<] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hHalf.add (hPow.const_mul CE)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hHalf hUpper
    (mem_of_superset (Ico_mem_nhdsLT huIn0) fun u hu => (hBounds u hu).1)
    (mem_of_superset (Ico_mem_nhdsLT huIn0) fun u hu => (hBounds u hu).2)

/-- Graph node COV-BG-LIM (COVERING L.20–26, L.59–62), instantiated on the
single landed B0 background. The exterior coefficient and admissibility
thresholds are fixed before the original cone, width and slice. -/
theorem covBgLim_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    ∀ uIn0 V0 : ℝ, |uIn0| ≤ U → uIn0 < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn0 V0) Ω r φ ∧
      (∀ u ∈ Ico uIn0 0, r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u)) ∧
      ∀ Vflat ∈ Ioo 0 V0,
        (∀ u ∈ Ico uIn0 0, |u| / 2 ≤ r (u, Vflat) ∧
          r (u, Vflat) ≤ |u| / 2 + CE * |u| ^ (b0c n ^ 2 + 2)) ∧
        Tendsto (fun u : ℝ => r (u, Vflat)) (𝓝[<] 0) (𝓝 0) := by
  obtain ⟨U, Vstar, κ, CE, CI, hU, hVstar, hκ, hCE, hCI, hBackground⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  refine ⟨U, Vstar, CE, hU, hVstar, hCE, ?_⟩
  intro uIn0 V0 hu huIn0 hV0 hWidth
  obtain ⟨Ω, r, φ, hSol, _, _, hPos, _, _, hExt⟩ := hBackground uIn0 V0 hu huIn0 hV0 hWidth
  refine ⟨Ω, r, φ, hSol.1, fun u hu => ⟨(hSol.2.2 u hu).1, (hSol.2.2 u hu).2.2.1⟩, ?_⟩
  intro Vflat hVflat
  exact covBgLim n huIn0 hVflat r
    (fun p hp => ⟨(hPos.2 p hp).1, (hPos.2 p hp).2.1⟩)
    (fun p hp => (hExt.2.2 p hp).2.2.2.2.2.2.1)

end CriticalCollapse.FrontierCut
