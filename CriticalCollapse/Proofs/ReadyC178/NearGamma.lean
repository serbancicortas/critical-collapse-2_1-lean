module

public import Mathlib
public import CriticalCollapse.Proofs.ReadyC178.NearN

@[expose] public section

namespace CriticalCollapse.ReadyC178

open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Abel SideS
open _root_.CriticalCollapse.Inv

/-- Graph node `LOC4-UC#near-gamma Λ < 0`, `J = [t₀,t₀+δ]`,
`F ∈ C²(J)`, `M = 4(1+|Λ|+‖F‖²_{C²})`, `δ ≤ δ₁₄(M)`, `X ∈ 𝒰_J`.
(i) `N_X` (the landed `scalarSource`) is `C¹`, vanishes on `Γ` and `|N_X| ≤ B_X ρ`,
`B_X = sup|∂_ρ N_X|`.
(ii) `Σ(F)` is the GT-CT-14 fixed point in `𝔅(M)` (in `𝒰_J`), and for `M' = max(M, ‖∂³r‖, ‖∂²ω‖,
4+4‖F‖²)`: an admissible `s_*` exists (`0 < s ≤ δ`, `s ≤ δ₁₄(M')`, `s (B_X+‖N_X‖_{C¹}) ≤ 1`, i.e.
`s ≤ (B_X+‖N_X‖_{C¹})⁻¹`), and for every admissible `s` and every `J' = [a,a+s] ⊆ J`, both `X` and
`Σ(F)` lie in `𝔅(M')` on `Δ_{J'}` and are fixed points of `Φ` there; and `X = Σ(F)` on
`S(s) = Δ_J ∩ {v-u ≤ s}` (`v-u = 2ρ`). -/
theorem locUCNearGamma_root {Λ t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (M : ℝ)
    (hM : M = 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2)) (hδM : δ ≤ delta14 M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    (ContDiffOn ℝ 1 (scalarSource t₀ δ X) (deltaJ t₀ δ) ∧
      (∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → scalarSource t₀ δ X (0, t) = 0) ∧
      (∀ p ∈ deltaJ t₀ δ, |scalarSource t₀ δ X p| ≤
        sideC0Norm t₀ δ (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) * p.1)) ∧
    ∃ Sg : Triple, Sg ∈ gtCt14Ball Λ t₀ δ F M ∧
      (EqOn Sg.1 (gtCt14Map Λ t₀ δ F Sg).1 (deltaJ t₀ δ) ∧
        EqOn Sg.2.1 (gtCt14Map Λ t₀ δ F Sg).2.1 (deltaJ t₀ δ) ∧
        EqOn Sg.2.2 (gtCt14Map Λ t₀ δ F Sg).2.2 (deltaJ t₀ δ)) ∧
      Sg ∈ classUJ Λ F t₀ δ ∧
      ∀ M' : ℝ, M' = max (max (max M (fieldOrderNorm 3 (deltaJ t₀ δ) X.1))
          (fieldOrderNorm 2 (deltaJ t₀ δ) X.2.1)) (4 + 4 * fC2Norm t₀ δ F ^ 2) →
        (∃ s : ℝ, 0 < s ∧ s ≤ δ ∧ s ≤ delta14 M' ∧
          s * (sideC0Norm t₀ δ (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) +
            DsS3.sideC1Norm t₀ δ (scalarSource t₀ δ X)) ≤ 1) ∧
        ∀ s : ℝ, 0 < s → s ≤ δ → s ≤ delta14 M' →
          s * (sideC0Norm t₀ δ (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) +
            DsS3.sideC1Norm t₀ δ (scalarSource t₀ δ X)) ≤ 1 →
          (∀ a : ℝ, Icc a (a + s) ⊆ Icc t₀ (t₀ + δ) →
            X ∈ gtCt14Ball Λ a s F M' ∧ Sg ∈ gtCt14Ball Λ a s F M' ∧
            (EqOn X.1 (gtCt14Map Λ a s F X).1 (deltaJ a s) ∧
              EqOn X.2.1 (gtCt14Map Λ a s F X).2.1 (deltaJ a s) ∧
              EqOn X.2.2 (gtCt14Map Λ a s F X).2.2 (deltaJ a s)) ∧
            (EqOn Sg.1 (gtCt14Map Λ a s F Sg).1 (deltaJ a s) ∧
              EqOn Sg.2.1 (gtCt14Map Λ a s F Sg).2.1 (deltaJ a s) ∧
              EqOn Sg.2.2 (gtCt14Map Λ a s F Sg).2.2 (deltaJ a s))) ∧
          (EqOn X.1 Sg.1 {p ∈ deltaJ t₀ δ | 2 * p.1 ≤ s} ∧
            EqOn X.2.1 Sg.2.1 {p ∈ deltaJ t₀ δ | 2 * p.1 ≤ s} ∧
            EqOn X.2.2 Sg.2.2 {p ∈ deltaJ t₀ δ | 2 * p.1 ≤ s}) := by
  refine ⟨nearGamma_N hδ hX, ?_⟩
  have hM4 : 4 * (1 + |Λ|) ≤ M := by
    rw [hM]; nlinarith [sq_nonneg (fC2Norm t₀ δ F)]
  -- Σ(F) from GT-CT-14 at M
  obtain ⟨hpos, -, hmain⟩ := LocBnc149.loc4Rad (t₀ := t₀) (δ := δ) (Mbar := M) hΛ hδ hF (le_of_eq hM.symm)
  obtain ⟨sm, hsm, -⟩ := hmain t₀ δ hδ hδM
  obtain ⟨hSball, hSfix, hScls, hSuniq, -⟩ := hsm F hF (le_of_eq hM.symm)
  refine ⟨sm F, hSball, hSfix, hScls, ?_⟩
  intro M' hM'
  have hMM' : M ≤ M' := by
    rw [hM']
    exact (le_max_left _ _).trans' ((le_max_left _ _).trans' (le_max_left _ _))
  have hM'F : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M' := by rw [← hM]; exact hMM'
  obtain ⟨hpos', -, hmain'⟩ := LocBnc149.loc4Rad (t₀ := t₀) (δ := δ) (Mbar := M') hΛ hδ hF hM'F
  -- the constants are nonnegative
  have hB0 : 0 ≤ sideC0Norm t₀ δ (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) := by
    have hN := (nearGamma_N hδ hX).1
    have hu := uniqueDiffOn_deltaJ t₀ hδ
    have hcont : ContinuousOn (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) (deltaJ t₀ δ) :=
      (hN.continuousOn_fderivWithin hu (by norm_num)).clm_apply continuousOn_const
    have hp0 : ((0 : ℝ), t₀) ∈ deltaJ t₀ δ := ⟨le_rfl, by linarith, by simp, by linarith⟩
    exact (abs_nonneg _).trans (abs_le_sideC0Norm hcont hp0)
  have hC1 : 0 ≤ DsS3.sideC1Norm t₀ δ (scalarSource t₀ δ X) := by
    unfold DsS3.sideC1Norm
    have hN := (nearGamma_N hδ hX).1
    have hp0 : ((0 : ℝ), t₀) ∈ deltaJ t₀ δ := ⟨le_rfl, by linarith, by simp, by linarith⟩
    exact (abs_nonneg _).trans ((abs_le_sideC0Norm hN.continuousOn hp0).trans (le_max_left _ _))
  have hSX : ∀ Y ∈ classUJ Λ F t₀ δ, EqOn Y.1 (sm F).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (sm F).2.1 (deltaJ t₀ δ) ∧ EqOn Y.2.2 (sm F).2.2 (deltaJ t₀ δ) := hSuniq
  have hsX := hSX X hX
  refine ⟨?_, ?_⟩
  · set K := sideC0Norm t₀ δ (partialU (deltaJ t₀ δ) (scalarSource t₀ δ X)) +
      DsS3.sideC1Norm t₀ δ (scalarSource t₀ δ X) with hK
    have hK0 : 0 ≤ K := add_nonneg hB0 hC1
    have hKp : 0 < 1 / (K + 1) := by positivity
    refine ⟨min δ (min (delta14 M') (1 / (K + 1))), lt_min hδ (lt_min hpos' hKp),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h1 : min δ (min (delta14 M') (1 / (K + 1))) ≤ 1 / (K + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ 1 / (K + 1) * K := by gcongr
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  · intro s hs hsδ hsM' hsK
    refine ⟨fun a hsub => ?_, ?_⟩
    · have hsub' : deltaJ a s ⊆ deltaJ t₀ δ := deltaJ_mono hsub hs.le
      obtain ⟨sm', hsm', -⟩ := hmain' a s hs hsM'
      have hFa : ContDiffOn ℝ 2 F (Icc a (a + s)) := hF.mono hsub
      have hnorm : 4 * (1 + |Λ| + fC2Norm a s F ^ 2) ≤ M' := by
        have h1 := fC2Norm_subinterval hδ hs hsub hF
        have h0 := fC2Norm_nonneg a s F
        have : fC2Norm a s F ^ 2 ≤ fC2Norm t₀ δ F ^ 2 := by gcongr
        linarith
      obtain ⟨hball', hfix', hcls', huniq', -⟩ := hsm' F hFa hnorm
      have hXa := gtCt14Uniqueness_restrictClass (a := a) (η := s) hδ hs hsub' hX
      have hSa := gtCt14Uniqueness_restrictClass (a := a) (η := s) hδ hs hsub' hScls
      obtain ⟨hx1, hx2, hx3⟩ := huniq' _ hXa
      obtain ⟨hs1, hs2, hs3⟩ := huniq' _ hSa
      refine ⟨gtCt14Ball_congr hball' hx1 hx2 hx3, gtCt14Ball_congr hball' hs1 hs2 hs3, ?_, ?_⟩
      · obtain ⟨c1, c2, c3⟩ := gtCt14Map_congr (Λ := Λ) F hx1 hx2 hx3
        obtain ⟨f1, f2, f3⟩ := hfix'
        exact ⟨fun p hp => (hx1 hp).trans ((f1 hp).trans (c1 hp).symm),
          fun p hp => (hx2 hp).trans ((f2 hp).trans (c2 hp).symm),
          fun p hp => (hx3 hp).trans ((f3 hp).trans (c3 hp).symm)⟩
      · obtain ⟨c1, c2, c3⟩ := gtCt14Map_congr (Λ := Λ) F hs1 hs2 hs3
        obtain ⟨f1, f2, f3⟩ := hfix'
        exact ⟨fun p hp => (hs1 hp).trans ((f1 hp).trans (c1 hp).symm),
          fun p hp => (hs2 hp).trans ((f2 hp).trans (c2 hp).symm),
          fun p hp => (hs3 hp).trans ((f3 hp).trans (c3 hp).symm)⟩
    · exact ⟨fun p hp => hsX.1 hp.1, fun p hp => hsX.2.1 hp.1, fun p hp => hsX.2.2 hp.1⟩

end CriticalCollapse.ReadyC178
