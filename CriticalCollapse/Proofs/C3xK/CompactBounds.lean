module

public import Mathlib
public import CriticalCollapse.Proofs.BpMon4.RadiusWave
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section
namespace CriticalCollapse.C3xK
open Set CentreExt

/-- MG §2.2 L.119–123: the four bounds called (K), with all derivatives
taken within the original development domain, as in C3-X L.572–576. -/
def ModelBounds (D S : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ p ∈ S,
    |partialU D φ p| + |partialV D φ p| ≤ K ∧
    (K⁻¹ ≤ Ω2 p ∧ Ω2 p ≤ K) ∧
    (K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K) ∧
    (K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K)

/-- Graph node C3X-K (C3-X L.572–576; scope L.50): on a closed
centre triangle in a C² development with Λ<0 and positive outgoing radius
derivative, all four (K) bounds hold for one finite solution-dependent K. -/
theorem c3xK_compactBounds
    {Λ rIn a : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (hsub : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ K : ℝ, ModelBounds D (centreTriangle 0 a) Ω2 r φ K := by
  let S := centreTriangle 0 a
  have hs := hdev.2.2.2.2.2.1
  have hu := hs.2.1
  have hΩ : ContinuousOn Ω2 S := hs.2.2.1.continuousOn.mono hsub
  have hΩpos : ∀ p ∈ S, 0 < Ω2 p := fun p hp => hs.2.2.2.2.2.1 p (hsub hp)
  have hru : ContinuousOn (partialU D r) S :=
    (DoubleNull.contDiffOn_partialU (n := 0)
      (hs.2.2.2.1.of_le (by norm_num)) hu).continuousOn.mono hsub
  have hrv : ContinuousOn (partialV D r) S :=
    (DoubleNull.contDiffOn_partialV (n := 0)
      (hs.2.2.2.1.of_le (by norm_num)) hu).continuousOn.mono hsub
  have hpu : ContinuousOn (partialU D φ) S :=
    (DoubleNull.contDiffOn_partialU (n := 0)
      (hs.2.2.2.2.1.of_le (by norm_num)) hu).continuousOn.mono hsub
  have hpv : ContinuousOn (partialV D φ) S :=
    (DoubleNull.contDiffOn_partialV (n := 0)
      (hs.2.2.2.2.1.of_le (by norm_num)) hu).continuousOn.mono hsub
  have hn : ∀ p ∈ S, 0 < -partialU D r p := fun p hp =>
    neg_pos.mpr (BpMon4.gt08_duRadiusNegative hdev hΛ (hsub hp))
  let F : ℝ × ℝ → ℝ := fun p =>
    |partialU D φ p| + |partialV D φ p| + Ω2 p + (Ω2 p)⁻¹ +
      partialV D r p + (partialV D r p)⁻¹ +
        (-partialU D r p) + (-partialU D r p)⁻¹
  have hFc : ContinuousOn F S := by
    exact ((((((hpu.abs.add hpv.abs).add hΩ).add
      (hΩ.inv₀ (fun p hp => (hΩpos p hp).ne'))).add hrv).add
      (hrv.inv₀ (fun p hp => (hv p hp).ne'))).add hru.neg).add
        (hru.neg.inv₀ (fun p hp => (hn p hp).ne'))
  obtain ⟨M, hM⟩ := (LocPos.isCompact_centreTriangle 0 a).bddAbove_image hFc
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro p hp
  have hb : F p ≤ max 1 M := (hM (mem_image_of_mem F hp)).trans (le_max_right _ _)
  have h1 := hΩpos p hp
  have h2 := hv p hp
  have h3 := hn p hp
  have hi1 : 0 ≤ (Ω2 p)⁻¹ := inv_nonneg.mpr h1.le
  have hi2 : 0 ≤ (partialV D r p)⁻¹ := inv_nonneg.mpr h2.le
  have hi3 : 0 ≤ (-partialU D r p)⁻¹ := inv_nonneg.mpr h3.le
  have hK : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbi1 : (Ω2 p)⁻¹ ≤ max 1 M := by dsimp [F] at hb; linarith [abs_nonneg (partialU D φ p), abs_nonneg (partialV D φ p)]
  have hbi2 : (partialV D r p)⁻¹ ≤ max 1 M := by dsimp [F] at hb; linarith [abs_nonneg (partialU D φ p), abs_nonneg (partialV D φ p)]
  have hbi3 : (-partialU D r p)⁻¹ ≤ max 1 M := by dsimp [F] at hb; linarith [abs_nonneg (partialU D φ p), abs_nonneg (partialV D φ p)]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp [F] at hb; linarith
  · exact (inv_le_comm₀ hK h1).mpr hbi1
  · dsimp [F] at hb; linarith [abs_nonneg (partialU D φ p), abs_nonneg (partialV D φ p)]
  · exact (inv_le_comm₀ hK h2).mpr hbi2
  · dsimp [F] at hb; linarith [abs_nonneg (partialU D φ p), abs_nonneg (partialV D φ p)]
  · exact (inv_le_comm₀ hK h3).mpr hbi3
  · dsimp [F] at hb; linarith [abs_nonneg (partialU D φ p), abs_nonneg (partialV D φ p)]

end CriticalCollapse.C3xK
