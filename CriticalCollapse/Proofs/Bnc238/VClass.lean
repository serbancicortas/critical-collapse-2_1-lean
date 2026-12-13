module

public import CriticalCollapse.Proofs.Bnc238.Corrector

/-!
# BNC09-00 step 2 (used by the corrector): `DΦ₀_X` maps `𝒱` to `𝒱`

: "`DΦ₀_X` maps `𝒱` to `𝒱`, since `S[g]` and `D[H]` have vanishing value and first
derivative on `Γ`". The radius component needs in addition `∂_ρ² D[H_r′Y] = H_r′Y = 0` on `Γ`,
which holds because `r = 0` and `Y_r = 0` there.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- Graph node BNC09-00#corrector (as used at L.128): for `X` the GT-CT-14 solution
with trace `F` (`classUJ Λ F t₀ δ`) and `Y ∈ 𝒱 ∩ (C³ × C² × C²)(Δ_J)`, the linearised map
`DΦ₀_X Y = (D[H_r′Y], D[H_ω′Y], S[N′Y])` lies in `𝒱`. -/
theorem linPhi0_mem_classV {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {X Y : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ))
    (hYV : Y ∈ LocBnc149.bnc0900ClassV (deltaJ t₀ δ)) :
    linPhi0 Λ t₀ δ X Y ∈ LocBnc149.bnc0900ClassV (deltaJ t₀ δ) := by
  have hu : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  have hRpos := (SmallSet2.Unique.ctxRepr_radiusFactor hδ hX).2.2
  obtain ⟨hr, hω, hφ, -⟩ := id hX
  obtain ⟨-, s2, s3⟩ := linSources_contDiffOn (Λ := Λ) hδ ⟨hr, hω, hφ⟩ hRpos hY
  -- the radius source is `C²`
  have s1 : ContDiffOn ℝ 2 (linRadiusSource Λ X Y) (deltaJ t₀ δ) :=
    (contDiffOn_const.mul hω.exp).mul
      (((hr.of_le (by norm_num)).mul hY.2.1).add (hY.1.of_le (by norm_num)))
  obtain ⟨c1, w1, z1, -⟩ := gtCtD1_kge1 t₀ hδ 1 (H := linRadiusSource Λ X Y) (by exact_mod_cast s1)
  obtain ⟨c2, -, z2, -⟩ := gtCtD1_kge1 t₀ hδ 0 (H := linLapseSource Λ t₀ δ X Y)
    (by exact_mod_cast s2)
  obtain ⟨-, -, z3⟩ := SideS3.gtCtS0_epd_positiveWidth hδ (g := linScalarSource t₀ δ X Y) s3
  set Dr := sideD (linRadiusSource Λ X Y) with hDr
  have cDr : ContDiffOn ℝ 3 Dr (deltaJ t₀ δ) := by exact_mod_cast c1
  have cDw : ContDiffOn ℝ 2 (sideD (linLapseSource Λ t₀ δ X Y)) (deltaJ t₀ δ) := by
    exact_mod_cast c2
  have hgam : ∀ s ∈ Icc t₀ (t₀ + δ), ((0 : ℝ), s) ∈ sideTriangle t₀ δ := fun s hs =>
    mem_deltaJ_gamma hδ hs
  have hrU : ContDiffOn ℝ 2 (partialU (deltaJ t₀ δ) Dr) (deltaJ t₀ δ) :=
    Calc.contDiffOn_partialU hu cDr
  have hrV : ContDiffOn ℝ 2 (partialV (deltaJ t₀ δ) Dr) (deltaJ t₀ δ) :=
    Calc.contDiffOn_partialV hu cDr
  have hV : ∀ s ∈ Icc t₀ (t₀ + δ), partialV (deltaJ t₀ δ) Dr (0, s) = 0 := fun s hs =>
    partialV_gamma_eq_zero hδ (cDr.differentiableOn (by norm_num)) (c := 0)
      (fun s' hs' => (z1 s' (hgam s' hs')).1) hs
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have htI := gamma_of_mem_deltaJ ht
    have hVU : partialV (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) Dr) (0, t) = 0 :=
      partialV_gamma_eq_zero hδ (hrU.differentiableOn (by norm_num)) (c := 0)
        (fun s' hs' => (z1 s' (hgam s' hs')).2) htI
    have hVV : partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) Dr) (0, t) = 0 :=
      partialV_gamma_eq_zero hδ (hrV.differentiableOn (by norm_num)) (c := 0) hV htI
    have hUV : partialU (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) Dr) (0, t) = 0 := by
      rw [← Calc.partialV_partialU_comm hu (subset_closure_interior_deltaJ t₀ hδ)
        (cDr.of_le (by norm_num)) ht]
      exact hVU
    have hUU : partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) Dr) (0, t) = 0 := by
      have e := w1 _ ht
      have hH : linRadiusSource Λ X Y (0, t) = 0 := by
        have r0 := (classUJ_gamma_jets hδ hX htI).1.1
        have y0 := (hYV.1 t ht).1
        simp only [linRadiusSource, r0, y0]; ring
      change partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) Dr) (0, t) -
        partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) Dr) (0, t) = _ at e
      rw [hVV, hH, sub_zero] at e
      exact e
    exact ⟨(z1 t ht).1, (z1 t ht).2, hV t htI, hUU, hUV, hVU, hVV⟩
  · have htI := gamma_of_mem_deltaJ ht
    refine ⟨(z2 t ht).1, (z2 t ht).2, ?_⟩
    exact partialV_gamma_eq_zero hδ (cDw.differentiableOn (by norm_num)) (c := 0)
      (fun s' hs' => (z2 s' (hgam s' hs')).1) htI
  · exact ⟨(z3 t ht).1, (z3 t ht).2.1⟩

end CriticalCollapse.Bnc238
