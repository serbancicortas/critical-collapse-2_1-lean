module

public import CriticalCollapse.Proofs.Gt13.Canonical
public import CriticalCollapse.Proofs.FlaCm3.Local
public import CriticalCollapse.Proofs.S0R.Core
public import CriticalCollapse.Proofs.SideS3.S0Regularity
public import CriticalCollapse.Proofs.Calc.PartialCalc

/-!
# GT-CT-14, the free part `A[F]` of the map `Φ` on `Δ_J`

For `F ∈ C²(J)` (one-sided at the ends of `J`), `A[F](ρ,t) = flatA F t ρ` is
`C²(Δ_J)`, has centre values `F, 0` (GT-13(a), FL-A) and solves `L₀ A[F] = 0` on the whole
closed triangle, with the S0R centre extension of `L₀`.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology Abel Loc4 Loc4b S0R Flat

/-- `A[F]` in `(ρ,t)` coordinates. -/
noncomputable def centreA (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := flatA F p.2 p.1

theorem centreA_contDiff {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) : ContDiff ℝ 2 (centreA G) :=
  (flA_C2 hG).comp (contDiff_snd.prodMk contDiff_fst)

theorem partialU_of_mem_interior {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior D) : partialU D f p = partialU univ f p := by
  simp only [partialU, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp),
    fderivWithin_univ]

theorem partialV_of_mem_interior {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior D) : partialV D f p = partialV univ f p := by
  simp only [partialV, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp),
    fderivWithin_univ]

theorem partialUU_of_mem_interior {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior D) :
    partialU D (partialU D f) p = partialU univ (partialU univ f) p := by
  have he : partialU D f =ᶠ[𝓝 p] partialU univ f := by
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    exact partialU_of_mem_interior hq
  simp only [partialU, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp),
    fderivWithin_univ]
  rw [he.fderiv_eq]

theorem partialVV_of_mem_interior {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior D) :
    partialV D (partialV D f) p = partialV univ (partialV univ f) p := by
  have he : partialV D f =ᶠ[𝓝 p] partialV univ f := by
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    exact partialV_of_mem_interior hq
  simp only [partialV, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp),
    fderivWithin_univ]
  rw [he.fderiv_eq]

/-- `A[F]` only depends on `F|_J` on `Δ_J` (FL-A). -/
theorem centreA_eqOn {F G : ℝ → ℝ} {t₀ δ : ℝ} (heq : EqOn G F (Icc t₀ (t₀ + δ))) :
    EqOn (centreA F) (centreA G) (deltaJ t₀ δ) := by
  intro p hp
  have h1 := flACm3_average_eq heq hp
  have h2 := flACm3_average_eq (F := G) (G := G) (fun _ _ => rfl) hp
  exact h1.trans h2.symm

/-- GT-13(a) / FL-A on `Δ_J`. For `F ∈ C²(J)`,
`A[F] ∈ C²(Δ_J)`, `A[F] = F` and `∂_ρ A[F] = 0` on `Γ ∩ Δ_J`, and `L₀ A[F] = 0` on `Δ_J`
(with the S0R centre extension `2∂_ρ² − ∂_t²` of `L₀` at `ρ = 0`). -/
theorem centreA_props {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) :
    ContDiffOn ℝ 2 (centreA F) (deltaJ t₀ δ) ∧
    (∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ →
      centreA F (0, t) = F t ∧ partialU (deltaJ t₀ δ) (centreA F) (0, t) = 0) ∧
    EqOn (flatL0 (deltaJ t₀ δ) (centreA F)) (fun _ => 0) (deltaJ t₀ δ) := by
  obtain ⟨G, hG, heq⟩ := flACm3_extension (by linarith : t₀ < t₀ + δ) 2 hF
  set D := deltaJ t₀ δ with hD
  have hAG := centreA_contDiff hG
  have hFG : EqOn (centreA F) (centreA G) D := centreA_eqOn heq
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hreg : ContDiffOn ℝ 2 (centreA F) D := hAG.contDiffOn.congr hFG
  -- the radial partial of the global representative on the centre
  have hgam : ∀ t, ((0 : ℝ), t) ∈ D → partialU D (centreA G) (0, t) = 0 := by
    intro t ht
    have hdiff : DifferentiableAt ℝ (centreA G) (0, t) := hAG.differentiable (by norm_num) _
    have h1 : partialU D (centreA G) (0, t) = partialU univ (centreA G) (0, t) := by
      simp only [partialU, fderivWithin_univ, hdiff.fderivWithin (hu _ ht)]
    rw [h1, (Gt13.gt13_partial_sections hdiff).1]
    exact (flA_drho_gamma hG t).deriv
  have hpU : EqOn (partialU D (centreA F)) (partialU D (centreA G)) D :=
    fun q hq => Calc.partialU_congr hFG hq
  refine ⟨hreg, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, (hpU ht).trans (hgam t ht)⟩
    rw [hFG ht]
    change flatA G t 0 = F t
    rw [flA_gamma]
    exact heq ⟨by linarith [ht.2.2.1], by linarith [ht.2.2.2]⟩
  · -- `L₀ A[G] = 0` on the interior, then by continuity on the closed triangle
    have hL0 : EqOn (flatL0 D (centreA F)) (flatL0 D (centreA G)) D := by
      intro q hq
      have hUU : partialU D (partialU D (centreA F)) q = partialU D (partialU D (centreA G)) q :=
        Calc.partialU_congr hpU hq
      have hVV : partialV D (partialV D (centreA F)) q = partialV D (partialV D (centreA G)) q :=
        Calc.partialV_congr (fun z hz => Calc.partialV_congr hFG hz) hq
      unfold flatL0
      rw [hUU, hVV, hpU hq]
    have hint : EqOn (flatL0 D (centreA G)) (fun _ => 0) (interior D) := by
      intro q hq
      have hρ := (SideS3.interior_sideTriangle_facts hq).1
      have hw := Gt13.gt13_radial_wave hG q hρ
      dsimp only at hw
      change (if q.1 = 0 then _ else _) = (0 : ℝ)
      simp only [hρ.ne', ↓reduceIte]
      rw [partialUU_of_mem_interior hq, partialVV_of_mem_interior hq,
        partialU_of_mem_interior hq]
      rw [div_eq_inv_mul]
      exact hw
    have hcont : ContinuousOn (flatL0 D (centreA G)) D :=
      continuousOn_flatL0 hδ hAG.contDiffOn hgam
    have hext : EqOn (flatL0 D (centreA G)) (fun _ => 0) D :=
      hint.of_subset_closure hcont continuousOn_const interior_subset
        (subset_closure_interior_deltaJ t₀ hδ)
    exact fun q hq => (hL0 hq).trans (hext hq)

end CriticalCollapse.GtCt14
