module

public import CriticalCollapse.Proofs.BnChainE.TopDataRegularity
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology BnChainE Elem

set_option autoImplicit false

/-- The prescribed top-data jets converge after translation on the overlap of
the two top edges. Both edges can be cut at arbitrary points of the compact
background chart, so the estimate also applies when the cutoff changes branches. -/
theorem bndThmp_top_jets_on_overlap
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {Λ εa εb ε₀ B : ℝ}
    {εn : ℕ → ℝ} {X : ℝ → ℝ}
    (ha : 0 < εa) (hab : εa < εb) (h₀ : ε₀ ∈ Icc εa εb)
    (hn : ∀ n, εn n ∈ Icc εa εb) (hlim : Tendsto εn atTop (𝓝 ε₀))
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hpos : ∀ p ∈ D, 0 < partialV D r p)
    (hwidth : ∀ ε ∈ Icc εa εb, uEps ε < X ε ∧ X ε ≤ B)
    (hmap : ∀ ε ∈ Icc εa εb, ∀ v ∈ Icc (uEps ε) B, (uEps ε, v) ∈ D) :
    let t := uEps ε₀
    let s := fun n => uEps (εn n) - t
    ∀ j ≤ 2, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ v ∈ Icc t (min (X ε₀) (X (εn n) - s n)),
        dist (iteratedDerivWithin j (bndTopData D Ω r φ ε₀) (Icc t (X ε₀)) v)
          (iteratedDerivWithin j (bndTopData D Ω r φ (εn n))
            (Icc (uEps (εn n)) (X (εn n))) (v + s n)) < δ := by
  intro t s j hj δ hδ
  let J := Icc εa εb
  let U := {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ Icc (uEps p.1) B}
  let F := fun p : ℝ × (ℝ × ℝ) =>
    (r p.2,
      (p.1 * (2 - p.1) * Real.log 2 + (1 - p.1)^2 *
        (Real.log (Ω p.2) - Real.log (partialV D r p.2)) +
        Real.log (partialV D r p.2), (1 - p.1) * φ p.2))
  let G := bndTopData D Ω r φ
  have hF : ContDiffOn ℝ 2 F (J ×ˢ D) := bndData_lift_regular hsol.2.1
    (hsol.2.2.1.of_le (by norm_num)) (hsol.2.2.2.1.of_le (by norm_num))
    (hsol.2.2.2.2.1.of_le (by norm_num)) (fun p hp => ⟨hsol.2.2.2.2.2.1 p hp, hpos p hp⟩)
  have hU : IsCompact U := by
    simpa only [U, J, mem_Icc, add_zero, zero_div] using
      (bndData_compact_carrier (X := fun _ => B) (δ := 0) ha continuousOn_const)
  have hproj : Prod.fst '' U ⊆ J := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  have hu : ContinuousOn uEps J :=
    bn01_continuousOn.mono (fun _ h => ha.trans_le h.1)
  have hjet := bndData_fibre_jets (S := U) ((uniqueDiffOn_Icc hab).prod hsol.2.1)
    hF (hu.mono hproj) (fun ε he => (hwidth ε (hproj he)).1.trans_le (hwidth ε (hproj he)).2)
    (fun ε he v hv => ⟨hproj he, hmap ε (hproj he) v hv⟩) (fun p hp => hp.2) j hj
  obtain ⟨η, hη, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hU.uniformContinuousOn_of_continuous hjet) δ hδ
  have hlimJ := tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hn⟩
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, t, Function.comp_def, sub_self] using ((hu ε₀ h₀).tendsto.comp hlimJ).sub_const t
  have restrict_jet (ε : ℝ) (he : ε ∈ J) (v : ℝ) (hv : v ∈ Icc (uEps ε) (X ε)) :
      iteratedDerivWithin j (G ε) (Icc (uEps ε) (X ε)) v =
        iteratedDerivWithin j (G ε) (Icc (uEps ε) B) v := by
    have hsub : Icc (uEps ε) (X ε) ⊆ Icc (uEps ε) B := Icc_subset_Icc_right (hwidth ε he).2
    have hreg : ContDiffOn ℝ 2 (G ε) (Icc (uEps ε) B) := by
      change ContDiffOn ℝ 2 (fun ζ => F (ε, uEps ε, ζ)) (Icc (uEps ε) B)
      exact hF.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
        (fun ζ hζ => ⟨he, hmap ε he ζ hζ⟩)
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc (hwidth ε he).1)
      (uniqueDiffOn_Icc ((hwidth ε he).1.trans_le (hwidth ε he).2))
      (hreg.of_le (by exact_mod_cast hj)) hv]
  filter_upwards [Metric.tendsto_nhds.mp hlim η hη, Metric.tendsto_nhds.mp hs η hη]
    with n hε hs' v hv
  have hv₀ : v ∈ Icc t (X ε₀) := ⟨hv.1, hv.2.trans (min_le_left _ _)⟩
  have hvn : v + s n ∈ Icc (uEps (εn n)) (X (εn n)) := by
    refine ⟨?_, by linarith [hv.2.trans (min_le_right _ _)]⟩
    dsimp [s]
    linarith [hv.1]
  rw [restrict_jet ε₀ h₀ v hv₀, restrict_jet (εn n) (hn n) _ hvn]
  apply hcont (ε₀, v) ⟨h₀, hv₀.1, hv₀.2.trans (hwidth ε₀ h₀).2⟩
    (εn n, v + s n) ⟨hn n, hvn.1, hvn.2.trans (hwidth _ (hn n)).2⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa only [dist_comm] using hε,
    by simpa only [Real.dist_eq, sub_add_cancel_left, dist_zero_right, Real.norm_eq_abs,
      abs_neg] using hs'⟩

end CriticalCollapse.Cond
