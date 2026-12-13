module

public import CriticalCollapse.Proofs.CextO3.C3Cover
public import CriticalCollapse.Proofs.Calc.PiecePaste

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CentreExt Filter Topology

/-- Graph node C3-UPG#cover, actual three-piece `C^m` pasting
(LOC4-SMOOTH#pasting). The relative
neighbourhood cover is proved geometrically for these exact source
pieces, so all derivatives remain within the closed target triangle. -/
theorem c3Upg_pasteContDiff {a τ η l0 : ℝ} {m : ℕ}
    {f : ℝ × ℝ → ℝ}
    (ha : τ < a) (hη : 0 < η) (hstep : η = l0/4) (hτ : η ≤ τ)
    (hold : ContDiffOn ℝ m f (centreTriangle 0 τ))
    (hfar : ContDiffOn ℝ m f (c3RestartFarCap a τ η l0))
    (hrestart : ContDiffOn ℝ m f
      (centreTriangle (τ-η) (min a (τ+3*l0/4)))) :
    ContDiffOn ℝ m f (centreTriangle 0 (min a (τ+3*l0/4))) := by
  let K := centreTriangle 0 (min a (τ+3*l0/4))
  have hl0 : 0 < l0 := by rw [hstep] at hη; linarith
  have hτnext : τ ≤ min a (τ+3*l0/4) := le_min (le_of_lt ha) (by linarith)
  have hOldSub : centreTriangle 0 τ ⊆ K :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans hτnext⟩
  have hFarSub : c3RestartFarCap a τ η l0 ⊆ K := fun _ hp => hp.2
  have hRestartSub : centreTriangle (τ-η) (min a (τ+3*l0/4)) ⊆ K :=
    fun _ hp => ⟨by linarith [hp.1,hτ],hp.2.1,hp.2.2⟩
  intro x hx
  have hlocal {P : Set (ℝ × ℝ)} (hPsub : P ⊆ K) (hP : P ∈ 𝓝[K] x)
      (hf : ContDiffOn ℝ m f P) : ContDiffWithinAt ℝ m f K x := by
    have hxp : x ∈ P := mem_of_mem_nhdsWithin hx hP
    refine (contDiffWithinAt_inter' hP).1 ?_
    rw [inter_eq_right.2 hPsub]
    exact hf x hxp
  rcases c3Upg_relativeNeighbourhoodCover hη hstep hx with h | h | h
  · exact hlocal hOldSub h hold
  · exact hlocal hFarSub h hfar
  · exact hlocal hRestartSub h hrestart

/-- Graph node C3-UPG#cover, all three classical field orders paste
on the closed target triangle, including the centre and null edges. -/
theorem c3Upg_pasteFields {a τ η l0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (ha : τ < a) (hη : 0 < η) (hstep : η = l0/4) (hτ : η ≤ τ)
    (hold : ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hfar : ContDiffOn ℝ 3 Ω (c3RestartFarCap a τ η l0) ∧
      ContDiffOn ℝ 4 r (c3RestartFarCap a τ η l0) ∧
      ContDiffOn ℝ 3 φ (c3RestartFarCap a τ η l0))
    (hrestart : ContDiffOn ℝ 3 Ω (centreTriangle (τ-η) (min a (τ+3*l0/4))) ∧
      ContDiffOn ℝ 4 r (centreTriangle (τ-η) (min a (τ+3*l0/4))) ∧
      ContDiffOn ℝ 3 φ (centreTriangle (τ-η) (min a (τ+3*l0/4)))) :
    ContDiffOn ℝ 3 Ω (centreTriangle 0 (min a (τ+3*l0/4))) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 (min a (τ+3*l0/4))) ∧
      ContDiffOn ℝ 3 φ (centreTriangle 0 (min a (τ+3*l0/4))) := by
  exact ⟨c3Upg_pasteContDiff ha hη hstep hτ hold.1 hfar.1 hrestart.1,
    c3Upg_pasteContDiff ha hη hstep hτ hold.2.1 hfar.2.1 hrestart.2.1,
    c3Upg_pasteContDiff ha hη hstep hτ hold.2.2 hfar.2.2 hrestart.2.2⟩

end CriticalCollapse.CextO3
