module

public import CriticalCollapse.Proofs.Skel.COV_GAUGE
public import CriticalCollapse.Proofs.Skel.COV_ROOT_centre_profile
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainC.Boundary

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 B0ChainB Elem FrontierBP

set_option autoImplicit false

/-- Restrict the solution and its normalized centre data to the later cone. -/
private theorem restrictSolution {n : ℕ} (hn : 4 ≤ n) {Λ uIn u1 V0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu1 : u1 ∈ Ico uIn 0) (hV0 : 0 < V0)
    (hsol : IsB0Solution n Λ uIn V0 Ω r φ) : IsB0Solution n Λ u1 V0 Ω r φ := by
  have hsub : b0P n u1 V0 ⊆ b0P n uIn V0 :=
    fun _ hp => ⟨hu1.1.trans hp.1, hp.2⟩
  have hpaper : b0D u1 ⊆ b0D uIn := fun _ hp => ⟨hu1.1.trans hp.1, hp.2⟩
  have hdiff := CovRootA.uniqueDiffOn_b0P hn (uIn := u1) hV0
  refine ⟨Model2.isDoubleNullSolution_mono hsol.1 hsub hdiff, ?_, ?_⟩
  · intro k
    obtain ⟨hΩ, hr, hφ⟩ := hsol.2.1 k
    exact ⟨hΩ.mono hpaper, hr.mono hpaper, hφ.mono hpaper⟩
  · intro u hu
    have hp : (u, b0VGamma n u) ∈ b0P n u1 V0 :=
      ⟨hu.1, hu.2, le_rfl, (b0Vchart_neg (n := n) hu.2).le.trans hV0.le⟩
    have hrDiff := hsol.1.2.2.2.1.differentiableOn (by norm_num) _ (hsub hp)
    have hU := Model2.partialU_subset hsub hdiff hp hrDiff
    have hV := Model2.partialV_subset hsub hdiff hp hrDiff
    obtain ⟨hr, hm, hφ, hnorm⟩ := hsol.2.2 u ⟨hu1.1.trans hu.1, hu.2⟩
    exact ⟨hr, by simpa only [hawkingMass, hU, hV] using hm, hφ,
      by simpa only [hV] using hnorm⟩

/-- COVERING §2.4 and §5: the gauge profile holds in every maximal zero
development, with the same centre endpoint and proper-time integral. -/
theorem COV_ROOT_centre_profile_of_skel (h_COV_GAUGE : Skel.COV_GAUGE) :
    Skel.COV_ROOT_centre_profile := by
  intro n hn Λ hΛ κ C C_I uIn V0 Ωb rb φb hbg Vflat hVflat u1 hu1 rIn φ₀ D Ω2 r ψ hmax
  let vStar := gaugeF u1 rb 0
  let D₀ := gaugeD rIn vStar
  obtain ⟨⟨hF, hf, _, _⟩, _, _, hprofile⟩ := h_COV_GAUGE hn hΛ hbg hVflat hu1
  have hvStar : 0 < vStar :=
    let hs := (hf 1 le_rfl).mapsTo (show u1 ∈ Ico u1 0 from ⟨le_rfl, hu1.2⟩)
    hs.1.trans_lt hs.2
  have hV0 := hVflat.1.trans hVflat.2
  have hcut : vStar < 2 * rIn := by
    have hcentre := (b0Vchart_neg (n := n) hu1.2).le
    have hlt := hF.strictMonoOn ⟨hcentre, hVflat.1.le⟩
      ⟨hcentre.trans hVflat.1.le, le_rfl⟩ hVflat.1
    change gaugeF u1 rb 0 < 2 * (gaugeF u1 rb Vflat / 2)
    linarith only [hlt]
  have hsol := restrictSolution hn hu1 hV0 hbg.1
  have hext : ∀ p ∈ regionExt u1 V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt u1 V0) rb p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) := by
    intro p hp
    have hsub : regionExt u1 V0 ⊆ regionExt uIn V0 :=
      fun _ hq => ⟨hu1.1.trans hq.1, hq.2⟩
    have hextSub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun _ hq =>
      ⟨hq.1, hq.2.1, (b0Vchart_neg (n := n) hq.2.1).le.trans hq.2.2.1, hq.2.2.2⟩
    have hrectangle : regionExt u1 V0 = Ico u1 0 ×ˢ Icc 0 V0 := by
      ext q
      simp only [regionExt, mem_ofPred_eq, mem_prod, mem_Ico, mem_Icc, and_assoc]
    have hdiff : UniqueDiffOn ℝ (regionExt u1 V0) := by
      rw [hrectangle]
      exact (uniqueDiffOn_Ico u1 0).prod (uniqueDiffOn_Icc hV0)
    rw [Model2.partialV_subset hsub hdiff hp
      ((hbg.1.1.2.2.2.1.mono hextSub).differentiableOn (by norm_num) p (hsub hp))]
    exact hbg.2.2.1 p (hsub hp)
  -- B0-ALLMAX specialized to the fields of the supplied background.
  obtain ⟨hD, hΩ, _, hψ⟩ :=
    b0Allmax_fromSolution_of_inputs hn hΛ hu1.2 ⟨hVflat.1, hVflat.2.le⟩ hsol hext
      D Ω2 r ψ hmax
  change D = D₀ at hD
  have hboundary : centerEndpoint D₀ = {(vStar, vStar)} :=
    (B0ChainC.b0Bdry hvStar hcut (D := D₀) rfl).2.2.1
  refine ⟨(vStar, vStar), ?_, ?_⟩
  · rw [hD, hboundary]
    exact mem_singleton _
  · intro s hs
    have hs₀ : (s, s) ∈ D₀ := hD ▸ hs
    have hsI : s ∈ Ico 0 vStar := ⟨hs₀.1.1, hs₀.2⟩
    have hproper := (hprofile s hsI).2.2.1
    -- The two lapses agree up to the endpoint, which has measure zero.
    have hIntegral : (∫ σ in s..vStar, Real.sqrt (Ω2 (σ, σ))) =
        ∫ σ in s..vStar, Real.sqrt (gaugeLapse n u1 V0 Ωb rb (σ, σ)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hsI.2.le
      intro σ hσ
      exact congrArg Real.sqrt (hΩ (show (σ, σ) ∈ D₀ from
        ⟨⟨hsI.1.trans hσ.1.le, le_rfl, hσ.2.le.trans hcut.le⟩, hσ.2⟩))
    change ψ (s, s) = -b0c n * Real.log (∫ σ in s..vStar, Real.sqrt (Ω2 (σ, σ)))
    rw [hψ hs₀, hIntegral]
    exact hproper

end CriticalCollapse.Cond
