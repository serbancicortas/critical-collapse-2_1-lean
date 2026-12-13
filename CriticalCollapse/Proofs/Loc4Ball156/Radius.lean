module

public import CriticalCollapse.Proofs.Loc4Ball156.Slice

/-!
The radius `r` rows of the LOC4-BALL table and the
induced bounds on `R = ∫₀¹ ∂_ρ r(sρ,t) ds`.
-/

@[expose] public section

namespace CriticalCollapse.Loc4Ball156

open Set Abel Loc4 Loc4b CentreExt SmallSet2.Unique CriticalCollapse.GtCt14

/-- The `r` rows of the table: second, first and zeroth jets of a `C³` radius with the centre jet
`r = 0, r_ρ = 1, r_ρρ = 0` on `Γ` and `|∂³ r| ≤ M`. -/
theorem radius_jet_bounds {t₀ δ : ℝ} (hδ : 0 < δ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ)) {M : ℝ}
    (hG : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → r (0, t) = 0 ∧
      partialU (deltaJ t₀ δ) r (0, t) = 1 ∧
      partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) r) (0, t) = 0)
    (h3 : ∀ q ∈ deltaJ t₀ δ, ∀ d₁ d₂ d₃ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (pd (deltaJ t₀ δ) d₃ r)) q| ≤ M) :
    (∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ r) p| ≤ p.1 * M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ d : Bool,
      |pd (deltaJ t₀ δ) d r p - (if d then 1 else 0)| ≤ p.1 ^ 2 * M / 2) ∧
    (∀ p ∈ deltaJ t₀ δ, |r p - p.1| ≤ p.1 ^ 3 * M / 6) := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hcl : D ⊆ closure (interior D) := subset_closure_interior_deltaJ t₀ hδ
  have r1 : ContDiffOn ℝ 1 r D := hr.of_le (by norm_num)
  have r2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have rU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_dirD (e := (1, 0)) hu hr
  have rV : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_dirD (e := (0, 1)) hu hr
  have rUU : ContDiffOn ℝ 1 (partialU D (partialU D r)) D := contDiffOn_dirD (e := (1, 0)) hu rU
  have g0 : ∀ t, ((0 : ℝ), t) ∈ D → r (0, t) = 0 := fun t ht => (hG t ht).1
  have vt0 : ∀ t, ((0 : ℝ), t) ∈ D → partialV D r (0, t) = 0 := fun t ht => by
    simpa [pd] using pdT_centre hδ r1 g0 t ht
  have two : ∀ p ∈ D, ∀ d₁ d₂ : Bool, |pd D d₁ (pd D d₂ r) p| ≤ p.1 * M := by
    intro p hp d₁ d₂
    have hc : ∀ t, ((0 : ℝ), t) ∈ D → pd D d₁ (pd D d₂ r) (0, t) = 0 := by
      intro t ht
      cases d₁ <;> cases d₂
      · -- t t
        have := pdT_centre hδ (f := partialV D r) (c := 0) (rV.of_le (by norm_num)) vt0 t ht
        simpa [pd] using this
      · -- t ρ
        have := pdT_centre hδ (f := partialU D r) (c := 1) (rU.of_le (by norm_num))
          (fun t ht => (hG t ht).2.1) t ht
        simpa [pd] using this
      · -- ρ t
        have hcomm := partialV_partialU_comm hu hcl r2 ht
        have := pdT_centre hδ (f := partialU D r) (c := 1) (rU.of_le (by norm_num))
          (fun t ht => (hG t ht).2.1) t ht
        have h' : partialU D (partialV D r) (0, t) = 0 := by
          rw [← hcomm]; simpa [pd] using this
        simpa [pd] using h'
      · simpa [pd] using (hG t ht).2.2
    have hg1 : ContDiffOn ℝ 1 (pd D d₁ (pd D d₂ r)) D :=
      contDiffOn_pd hδ (n := 1) (f := pd D d₂ r) (contDiffOn_pd hδ (n := 2) hr d₂) d₁
    have := slice_bound (g := pd D d₁ (pd D d₂ r)) (c := 0) (c' := 0) (K := M)
      (hg1.differentiableOn one_ne_zero) 0 hc
      (fun q hq => by simpa [pd] using h3 q hq true d₁ d₂) hp
    simpa [mul_comm] using this
  have first : ∀ p ∈ D, ∀ d : Bool,
      |pd D d r p - (if d then 1 else 0)| ≤ p.1 ^ 2 * M / 2 := by
    intro p hp d
    have hg1 : ContDiffOn ℝ 1 (pd D d r) D := (contDiffOn_pd hδ (n := 2) hr d).of_le (by norm_num)
    have := slice_bound (g := pd D d r) (c := if d then 1 else 0) (c' := 0) (K := M)
      (hg1.differentiableOn one_ne_zero) 1
      (by
        intro t ht
        cases d
        · simpa [pd] using pdT_centre hδ r1 g0 t ht
        · simpa [pd] using (hG t ht).2.1)
      (fun q hq => by simpa [pd, mul_comm] using two q hq true d) hp
    norm_num at this
    have e : M * p.1 ^ 2 / 2 = p.1 ^ 2 * M / 2 := by ring
    simpa [e] using this
  refine ⟨two, first, ?_⟩
  intro p hp
  have := slice_bound (g := r) (c := 0) (c' := 1) (K := M / 2)
    (r1.differentiableOn one_ne_zero) 2 g0
    (fun q hq => by
      have h := first q hq true
      simp only [ite_true] at h
      have e : q.1 ^ 2 * M / 2 = M / 2 * q.1 ^ 2 := by ring
      simpa [pd, e] using h) hp
  norm_num at this
  have e : M / 2 * p.1 ^ 3 / 3 = p.1 ^ 3 * M / 6 := by ring
  simpa [e] using this

/-- `|R - 1| ≤ ρ² M / 2 R = ∫₀¹ ∂_ρ r(sρ,t) ds`, from the first-jet row. -/
theorem loc4R_sub_one_le {t₀ δ : ℝ} (hδ : 0 < δ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ)) {M : ℝ} (hM : 0 ≤ M)
    (hfirst : ∀ q ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) r q - 1| ≤ q.1 ^ 2 * M / 2)
    {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |loc4R t₀ δ r p - 1| ≤ p.1 ^ 2 * M / 2 := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have rU : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_dirD (e := (1, 0)) hu hr
  have hint := intI (rhoStar_deltaJ t₀ δ) 0 rU.continuousOn hp
  have hint' : IntervalIntegrable (fun s : ℝ => partialU D r (s * p.1, p.2))
      MeasureTheory.volume 0 1 := by
    simpa [scaleRho] using hint
  have hsub : loc4R t₀ δ r p - 1 =
      ∫ s in (0 : ℝ)..1, (partialU D r (s * p.1, p.2) - 1) := by
    rw [intervalIntegral.integral_sub hint' (by simp)]
    simp [loc4R]
    rfl
  rw [hsub]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun s : ℝ => partialU D r (s * p.1, p.2) - 1) (C := p.1 ^ 2 * M / 2)
    (fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := mem_Icc_of_mem_uIoc hs
      have hmem := rhoStar_deltaJ t₀ δ p hp s hs'
      have h := hfirst _ hmem
      simp only [scaleRho] at hmem h
      rw [Real.norm_eq_abs]
      calc _ ≤ (s * p.1) ^ 2 * M / 2 := by simpa [mul_comm] using h
        _ ≤ p.1 ^ 2 * M / 2 := by
          have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs'.1, hs'.2]
          have : (s * p.1) ^ 2 ≤ p.1 ^ 2 := by
            rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hs2
          nlinarith)
  simpa [Real.norm_eq_abs] using this

end CriticalCollapse.Loc4Ball156
