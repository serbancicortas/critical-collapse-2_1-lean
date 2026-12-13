module

public import CriticalCollapse.Proofs.Cext206.C3Cone
public import CriticalCollapse.Proofs.CextO3.C3Cover
public import CriticalCollapse.Proofs.GtChain176.Regularity

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO3

/-- Graph node C3-UPG#far-rectangle, classical regularity clause
: the actual far rectangle is C³ from the old C³
triangle and source cone datum. All C3-HOL regularity and positive-radius
inputs are produced internally, including on every boundary edge. -/
theorem c3Upg_far_regularity {Λ R a τ η l0 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hD : centreTriangle 0 a ⊆ D) (haR : a ≤ 2*R)
    (hτa : τ < a) (hη : 0 < η) (hητ : η ≤ τ) (hstep : η = l0/4)
    (hold : ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 3 φ (centreTriangle 0 τ)) :
    ContDiffOn ℝ 3 Ω (c3RestartFar a τ η l0) ∧
      ContDiffOn ℝ 4 r (c3RestartFar a τ η l0) ∧
      ContDiffOn ℝ 3 φ (c3RestartFar a τ η l0) := by
  let uB := τ-η+η/4
  let vB := τ-η/2
  let vT := min a (τ-η+2*l0)
  let Q := c3RestartFar a τ η l0
  have hu : (0:ℝ) < uB := by dsimp [uB]; linarith
  have hl0 : 0 < l0 := by rw [hstep] at hη; linarith
  have hv : vB < vT := by
    dsimp [vB,vT]
    apply lt_min <;> linarith
  have hv0 : 0 ≤ vB := by dsimp [vB]; linarith
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hQD : Q ⊆ D := c3RestartFar_subset_development hD hη.le
  have hs := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1 hQD hQ
  have hpos : ∀ p ∈ Q, 0 < r p := by
    intro p hp
    have hr := hdev.2.2.2.2.2.2.1 p (hQD hp)
    have hsep := c3RestartFar_separation hp
    have hne : p ∉ centerLine := by
      intro he
      change p.1 = p.2 at he
      linarith
    exact lt_of_le_of_ne hr.1 (Ne.symm (fun he => hne (hr.2.mp he)))
  have hQne : Q.Nonempty := ⟨(0,vB),⟨⟨le_rfl,hu.le⟩,⟨le_rfl,hv.le⟩⟩⟩
  obtain ⟨p,hp,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hQne
    hs.2.2.2.1.continuousOn
  have hr0 : 0 < r p := hpos p hp
  have hBmap : MapsTo (fun u : ℝ => ((u,vB) : ℝ × ℝ)) (Icc 0 uB) (centreTriangle 0 τ) := by
    intro u hu'
    exact ⟨hu'.1,by dsimp [uB,vB] at *; linarith [hu'.2],by dsimp [vB]; linarith⟩
  have hΩold : ∀ p ∈ centreTriangle 0 τ, 0 < Ω p := by
    intro p hp
    exact hdev.2.2.2.2.2.1.2.2.2.2.2.1 p
      (hD ⟨hp.1,hp.2.1,hp.2.2.trans hτa.le⟩)
  have hrB : ContDiffOn ℝ 4 (fun u => r (u,vB)) (Icc 0 uB) :=
    hold.2.1.comp (contDiffOn_id.prodMk contDiffOn_const) hBmap
  have hwB : ContDiffOn ℝ 3 (fun u => Real.log (Ω (u,vB))) (Icc 0 uB) :=
    (hold.1.log (fun p hp => (hΩold p hp).ne')).comp
      (contDiffOn_id.prodMk contDiffOn_const) hBmap
  have hφB : ContDiffOn ℝ 3 (fun u => φ (u,vB)) (Icc 0 uB) :=
    hold.2.2.comp (contDiffOn_id.prodMk contDiffOn_const) hBmap
  have hB := (hrB.of_le (by norm_num)).prodMk (hwB.prodMk hφB)
  obtain ⟨hL,hrL⟩ := c3Upg_cone_regularity hdev hd hv0 hv
    ((min_le_left _ _).trans haR)
  have h3 := GtChain176.c3Hol_regularity hu hv hr0 hs (fun q hq => hmin hq) hB hL hrB hrL
  exact ⟨h3.2.2.1,h3.2.2.2.1,h3.2.2.2.2.1⟩

end CriticalCollapse.Cext206
